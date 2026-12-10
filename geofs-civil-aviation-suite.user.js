// ==UserScript==
// @name         GeoFS Civil Aviation Realism Suite
// @namespace    https://github.com/geofs-civil-suite
// @version      2.2.0
// @description  Civil aviation realism for GeoFS, for commercial airliners only: GPWS with predictive terrain awareness, takeoff gear-up warning, cockpit audio, TCAS traffic, stabilised-approach monitor, spoiler arming, flight-plan progress and landing debrief. Other aircraft get a statistics-only panel. Telemetry only: no WebGL or shader changes.
// @author       ismailovisroilzhon-aloliz
// @license      MIT
// @match        https://www.geo-fs.com/geofs.php*
// @match        https://geo-fs.com/geofs.php*
// @match        https://beta.geo-fs.com/geofs.php*
// @run-at       document-idle
// @noframes
// @grant        none
// ==/UserScript==

/*
 * GeoFS Civil Aviation Realism Suite v2.2.0
 *
 * Design rules
 *  - Read-only access to GeoFS telemetry (geofs.animation.values, geofs.aircraft.instance,
 *    geofs.flightPlan, terrain sampling, multiplayer.visibleUsers). The only write is the spoiler command.
 *  - Every GeoFS read goes through Telemetry, FlightPlanReader, TerrainProbe and the multiplayer helpers.
 *    If GeoFS changes a property name, those are the only places to fix.
 *  - Missing data is "unknown", never zero, and the related alerts stay silent.
 *  - Each module runs inside a guard: repeated errors pause that module, not the whole suite.
 *
 * Aircraft scope (new in 2.2.0):
 *   Alerts, callouts, voices, TCAS and scoring run ONLY for aircraft recognised as commercial airliners
 *   (see AircraftProfile). Every other aircraft (Cessna, other light aircraft, fighters, helicopters...) gets no
 *   alerts and no restrictions; Alt+Shift+H just opens a statistics-only panel. A per-aircraft override in the
 *   panel (MORE > "Alerts for this aircraft") lets you turn alerts on for an airliner the name list does not know.
 *
 * Audio priority bands (AudioManager.band):
 *   band 3 (priority >= 80)  critical: PULL UP, TERRAIN, GEAR, sink rate, TCAS RA
 *   band 2 (priority 40-79)  flight operation callouts: 80 kt, V1, Rotate, positive rate, altitudes, TCAS TA
 *   band 1 (priority < 40)   system notifications: configuration alerts, cabin PA
 *
 * Audio: sounds and voices are MP3 files streamed from REPO_RAW_BASE (section 5) through a Web Audio DSP chain.
 *        If a spoken clip is missing, the browser's built-in speech reads the phrase instead (setting
 *        "Browser speech if a voice clip is missing"). GeoFSCivSuite.audioReport() lists what loaded.
 *
 * Console helpers:  GeoFSCivSuite.debug()  .audioReport()  .probeFlightPlan()  .probeTerrain()  .exportLog()  .destroy()
 * Shortcuts:        Shift+B arm/disarm spoilers (airliners only)     Alt+Shift+H show/hide the HUD
 */
(function () {
  'use strict';

  // Replace an older instance (script reloaded, or two copies installed).
  try {
    if (window.GeoFSCivSuite && typeof window.GeoFSCivSuite.destroy === 'function') {
      window.GeoFSCivSuite.destroy();
    }
  } catch (_) { /* ignore */ }

  /* ==========================================================================
   * 1. Constants and small utilities
   * ======================================================================== */
  const VERSION = '2.2.0';
  const TAG = '[CivSuite]';
  const SETTINGS_KEY = 'geofsCivSuite.settings.v2';
  const LEGACY_SETTINGS_KEY = 'geofsCivSuite.settings.v1';
  const VSPEEDS_KEY = 'geofsCivSuite.vspeeds.v1';
  const HISTORY_KEY = 'geofsCivSuite.history.v1';
  const OVERRIDE_KEY = 'geofsCivSuite.aircraftOverride.v1';

  const M_TO_FT = 3.280839895;
  const FT_TO_M = 0.3048;
  const MS_TO_KT = 1.943844492;
  const NM_M = 1852;
  const G0 = 9.80665;
  const EARTH_R = 6371008.8;

  const isNum = (v) => typeof v === 'number' && Number.isFinite(v);
  const clamp = (v, lo, hi) => Math.min(hi, Math.max(lo, v));
  const rad = (d) => (d * Math.PI) / 180;
  const deg = (r) => (r * 180) / Math.PI;
  const wrap180 = (d) => ((((d + 180) % 360) + 360) % 360) - 180;
  const wrap360 = (d) => ((d % 360) + 360) % 360;
  const ema = (prev, x, dt, tau) => (prev == null ? x : prev + (x - prev) * (1 - Math.exp(-dt / tau)));
  const pickNum = (obj, keys) => {
    if (!obj) return null;
    for (const k of keys) {
      const v = obj[k];
      if (isNum(v)) return v;
    }
    return null;
  };

  function haversineM(lat1, lon1, lat2, lon2) {
    const p1 = rad(lat1), p2 = rad(lat2);
    const dp = p2 - p1, dl = rad(wrap180(lon2 - lon1));
    const a = Math.sin(dp / 2) ** 2 + Math.cos(p1) * Math.cos(p2) * Math.sin(dl / 2) ** 2;
    return 2 * EARTH_R * Math.asin(Math.min(1, Math.sqrt(a)));
  }

  function bearingDeg(lat1, lon1, lat2, lon2) {
    const p1 = rad(lat1), p2 = rad(lat2), dl = rad(wrap180(lon2 - lon1));
    const y = Math.sin(dl) * Math.cos(p2);
    const x = Math.cos(p1) * Math.sin(p2) - Math.sin(p1) * Math.cos(p2) * Math.cos(dl);
    return wrap360(deg(Math.atan2(y, x)));
  }

  /** Point at a bearing and distance from (lat, lon). */
  function destPoint(lat, lon, brgDeg, distM) {
    const d = distM / EARTH_R, b = rad(brgDeg), p1 = rad(lat), l1 = rad(lon);
    const p2 = Math.asin(Math.sin(p1) * Math.cos(d) + Math.cos(p1) * Math.sin(d) * Math.cos(b));
    const l2 = l1 + Math.atan2(Math.sin(b) * Math.sin(d) * Math.cos(p1), Math.cos(d) - Math.sin(p1) * Math.sin(p2));
    return { lat: deg(p2), lon: wrap180(deg(l2)) };
  }

  /** East/north offset in metres of (lat, lon) from a reference point. Fine for ranges under ~100 km. */
  function enu(refLat, refLon, lat, lon) {
    return {
      e: rad(wrap180(lon - refLon)) * Math.cos(rad(refLat)) * EARTH_R,
      n: rad(lat - refLat) * EARTH_R,
    };
  }

  const Store = {
    get(key, fallback) {
      try {
        const raw = window.localStorage.getItem(key);
        return raw == null ? fallback : JSON.parse(raw);
      } catch (_) { return fallback; }
    },
    set(key, value) {
      try { window.localStorage.setItem(key, JSON.stringify(value)); return true; } catch (_) { return false; }
    },
  };

  const log = {
    info: (...a) => console.info(TAG, ...a),
    warn: (...a) => console.warn(TAG, ...a),
    error: (...a) => console.error(TAG, ...a),
  };
  const errorSeen = new Map();
  function reportError(scope, err) {
    const k = scope + ':' + (err && err.message);
    const t = Date.now();
    if (t - (errorSeen.get(k) || 0) < 30000) return;
    errorSeen.set(k, t);
    log.error(scope, err);
  }

  class Bus {
    constructor() { this.map = new Map(); }
    on(evt, fn) {
      let list = this.map.get(evt);
      if (!list) this.map.set(evt, (list = []));
      list.push(fn);
      return () => { const i = list.indexOf(fn); if (i >= 0) list.splice(i, 1); };
    }
    emit(evt, data) {
      const list = this.map.get(evt);
      if (!list) return;
      for (const fn of list.slice()) {
        try { fn(data); } catch (e) { reportError('bus:' + evt, e); }
      }
    }
  }

  const DIGIT_WORDS = ['zero', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight', 'nine'];
  const flightLevelWords = (fl) =>
    'flight level ' + String(fl).padStart(3, '0').split('').map((d) => DIGIT_WORDS[+d]).join(' ');

  function fmtDuration(minutes) {
    if (!isNum(minutes) || minutes < 0) return '--';
    const total = Math.round(minutes);
    const h = Math.floor(total / 60), m = total % 60;
    return h > 0 ? `${h}h ${String(m).padStart(2, '0')}m` : `${m} min`;
  }

  function fmtDurationSpoken(minutes) {
    if (!isNum(minutes) || minutes < 0) return '';
    const total = Math.max(1, Math.round(minutes));
    const h = Math.floor(total / 60), m = total % 60;
    const parts = [];
    if (h) parts.push(`${h} hour${h > 1 ? 's' : ''}`);
    if (m) parts.push(`${m} minute${m > 1 ? 's' : ''}`);
    return parts.join(' and ');
  }

  /* ==========================================================================
   * 2. Settings and per-aircraft V-speeds
   * ======================================================================== */
  const DEFAULT_SETTINGS = Object.freeze({
    hudVisible: true,
    hudCollapsed: false,
    hudX: -1,
    hudY: -1,
    voice: true,
    volume: 0.9,
    speechFallback: true,    // read a phrase with browser speech when its MP3 clip is missing
    callouts: true,
    gpws: true,
    terrainAhead: true,      // use forward terrain sampling when GeoFS exposes it and it validates
    gearUpWarning: true,     // takeoff gear-retraction warning
    gearUpGraceSec: 6,       // seconds after liftoff before the gear-up warning may start
    tcas: true,
    pa: false,               // cabin PA is OFF by default (experimental)
    approachMonitor: true,
    strictAirliner: true,
    decisionHeight: 200,
  });

  class Settings {
    constructor() {
      this.data = Object.assign({}, DEFAULT_SETTINGS, this._load());
      this._timer = null;
      if (this._migrated) this.flush();
    }
    _load() {
      let raw = Store.get(SETTINGS_KEY, null);
      this._migrated = false;
      if (raw == null) {
        // Carry v1 preferences over, but never carry the old "cabin PA on" default.
        raw = Store.get(LEGACY_SETTINGS_KEY, null);
        if (raw && typeof raw === 'object') { raw = Object.assign({}, raw, { pa: false }); this._migrated = true; }
      }
      const out = {};
      if (raw && typeof raw === 'object') {
        for (const k of Object.keys(DEFAULT_SETTINGS)) {
          if (typeof raw[k] === typeof DEFAULT_SETTINGS[k]) out[k] = raw[k];
        }
      }
      return out;
    }
    get(k) { return this.data[k]; }
    set(k, v) {
      if (!(k in DEFAULT_SETTINGS) || typeof v !== typeof DEFAULT_SETTINGS[k]) return false;
      if (typeof v === 'number' && !Number.isFinite(v)) return false;
      if (k === 'volume') v = clamp(v, 0, 1);
      if (k === 'decisionHeight') v = clamp(Math.round(v), 0, 1000);
      if (k === 'gearUpGraceSec') v = clamp(Math.round(v), 2, 30);
      this.data[k] = v;
      clearTimeout(this._timer);
      this._timer = setTimeout(() => this.flush(), 300);
      return true;
    }
    flush() { clearTimeout(this._timer); Store.set(SETTINGS_KEY, this.data); }
  }

  class VSpeeds {
    constructor() {
      const m = Store.get(VSPEEDS_KEY, {});
      this.map = m && typeof m === 'object' ? m : {};
    }
    get(key) {
      const e = this.map[key];
      return e ? { v1: e.v1 || 0, vr: e.vr || 0, auto: !!e.auto } : { v1: 0, vr: 0, auto: false };
    }
    set(key, v1, vr, auto) {
      const c = (x) => (isNum(x) ? clamp(Math.round(x), 0, 400) : 0);
      this.map[key] = { v1: c(v1), vr: c(vr), auto: !!auto };
      Store.set(VSPEEDS_KEY, this.map);
    }
    /** After a takeoff with no user-entered speeds, derive VR/V1 from the speed we actually lifted off at. */
    learn(key, liftoffIas) {
      if (!isNum(liftoffIas) || liftoffIas < 60) return false;
      const cur = this.map[key];
      if (cur && !cur.auto && (cur.vr > 0 || cur.v1 > 0)) return false;
      const vr = Math.max(55, Math.floor((liftoffIas - 8) / 5) * 5);
      this.set(key, vr - 5, vr, true);
      return true;
    }
  }

  /* ==========================================================================
   * 2b. Aircraft profile: which aircraft the alerts apply to
   * ======================================================================== */
  /**
   * Non-airliners are excluded FIRST (military, light aircraft, business jets, helicopters, gliders),
   * then a name list of commercial airliners is applied. Anything the lists do not recognise is treated as
   * "not a supported airliner" (alerts off) and can be switched on per aircraft from the panel.
   * The names come from GeoFS aircraft records (for example "Boeing 737-700"); community aircraft may use
   * other names, which is what the per-aircraft override is for.
   */
  const NON_AIRLINER_RE = new RegExp('\\b(?:' + [
    // military and display aircraft
    'f[-\\s]?(?:4|5|14|15|16|18|22|35|86|104|117)[a-z]?', 'f\\/?a[-\\s]?18', 'a[-\\s]?(?:4|6|7|10)', 'av[-\\s]?8', 'harrier',
    'mig[-\\s]?\\d+', 'su[-\\s]?\\d+', 'sukhoi su', 'eurofighter', 'typhoon', 'rafale', 'gripen', 'tornado', 'mirage',
    'jaguar', 'hawk', 'tejas', 'b[-\\s]?(?:1b?|2|17|24|29|52)', 'c[-\\s]?(?:5|17|130|141)', 'kc[-\\s]?(?:10|46|135)',
    'p[-\\s]?(?:3|8|51)', 't[-\\s]?(?:6|38|45)', 'u[-\\s]?2', 'sr[-\\s]?71', 'blue angels', 'thunderbirds', 'spitfire',
    'bf[-\\s]?109', 'corsair', 'mustang', 'hurricane', 'lancaster', 'tu[-\\s]?(?:22|95|160)',
    // light aircraft and business jets
    'cessna', 'piper', 'cirrus', 'beech', 'bonanza', 'mooney', 'diamond', 'da[-\\s]?\\d{2}', 'robin', 'extra',
    'pitts', 'zlin', 'decathlon', 'cub', 'aerocat', 'tbm', 'pilatus', 'king ?air', 'citation', 'learjet', 'gulfstream',
    'falcon', 'challenger', 'global', 'phenom', 'legacy', 'hondajet', 'sr[-\\s]?22', 'cherokee', 'skyhawk', 'skylane',
    'caravan', 'kodiak', 'stinson', 'aeronca', 'ultralight',
    // helicopters, gliders, balloons, drones
    'glider', 'sailplane', 'balloon', 'helicopter', 'heli', 'robinson', 'r22', 'r44', 'bell', 'uh[-\\s]?\\d+',
    'ah[-\\s]?\\d+', 'chinook', 'apache', 'black ?hawk', 'seahawk', 'osprey', 'mi[-\\s]?\\d+', 'ka[-\\s]?\\d+',
    'ec[-\\s]?\\d+', 'drone', 'uav',
  ].join('|') + ')\\b', 'i');

  const AIRLINER_RE = new RegExp([
    'boeing', '\\bb[-\\s]?7[0-9]7\\b', '\\b7[0-9]7\\b', 'airbus', '\\ba[-\\s]?3\\d{2}\\b', '\\ba[-\\s]?2[0-3]\\d\\b',
    'embraer', '\\berj', '\\be[-\\s]?jet', '\\be[-\\s]?1[79]\\d\\b', '\\be[-\\s]?2[79]\\d\\b', 'crj', 'canadair rj',
    '\\batr[-\\s]?\\d', '\\bdash[-\\s]?8', 'dhc[-\\s]?8', '\\bq[-\\s]?400', '\\bsaab[-\\s]?(?:340|2000)', 'fokker',
    '\\bmd[-\\s]?(?:11|8\\d|9\\d)', '\\bdc[-\\s]?(?:3|6|7|8|9|10)\\b', 'tupolev', '\\btu[-\\s]?\\d{2,3}', 'ilyushin',
    '\\bil[-\\s]?\\d{2,3}', 'concorde', 'comac', '\\bc9[12]9\\b', 'arj21', 'superjet', '\\bssj', 'bae[-\\s]?146',
    'avro rj', '\\brj[-\\s]?\\d{2}', 'l[-\\s]?1011', 'tristar', 'vickers', 'vc[-\\s]?10', 'caravelle', 'trident',
    '\\ban[-\\s]?(?:12|24|26|72|74|124|140|148|158|225)\\b', 'antonov', '\\byak[-\\s]?(?:40|42)\\b',
  ].join('|'), 'i');

  function classifyAircraft(name) {
    const n = String(name || '');
    if (!n || /^unknown/i.test(n)) return { civil: false, reason: 'aircraft not recognised' };
    if (NON_AIRLINER_RE.test(n)) return { civil: false, reason: 'not a commercial airliner' };
    if (AIRLINER_RE.test(n)) return { civil: true, reason: 'commercial airliner' };
    return { civil: false, reason: 'not a recognised airliner' };
  }

  class AircraftProfile {
    constructor() {
      const m = Store.get(OVERRIDE_KEY, {});
      this.overrides = m && typeof m === 'object' ? m : {};
      this.cache = { key: null, auto: null };
    }
    evaluate(key, name) {
      if (this.cache.key !== key) this.cache = { key, auto: classifyAircraft(name) };
      const auto = this.cache.auto;
      const ov = typeof this.overrides[key] === 'boolean' ? this.overrides[key] : null;
      return {
        enabled: ov != null ? ov : auto.civil,
        auto: auto.civil, reason: auto.reason, overridden: ov != null,
        assumeRetractable: auto.civil,   // recognised airliners have retractable gear; other aircraft must prove it
      };
    }
    setOverride(key, v) {
      if (v == null) delete this.overrides[key]; else this.overrides[key] = !!v;
      Store.set(OVERRIDE_KEY, this.overrides);
    }
  }

  /* ==========================================================================
   * 3. Telemetry: the only module that reads aircraft state from GeoFS internals
   * ======================================================================== */
  const PHASE = Object.freeze({
    PARKED: 'PARKED', TAXI: 'TAXI', TAKEOFF: 'TAKEOFF', CLIMB: 'CLIMB', CRUISE: 'CRUISE',
    DESCENT: 'DESCENT', APPROACH: 'APPROACH', LANDING: 'LANDING', ROLLOUT: 'ROLLOUT',
  });

  function toBool(v) {
    if (v === true || v === 1) return true;
    if (v === false || v === 0) return false;
    if (isNum(v)) return v > 0;
    return null;
  }

  class Telemetry {
    constructor() { this.resetAll(); }

    resetAll() {
      this.hist = [];
      this.aircraftKey = null;
      this.offsetFt = 0;
      this.offsetInit = false;
      this.gearDownRef = null;
      this.gearMoved = false;
      this.vsGuard = { game: 0, derived: 0, n: 0, useDerived: false };
      this.vsAvg = null;
      this.vsMid = null;
      this.vsSm = null;
      this.vsSmPrev = null;
      this.hdgRate = 0;
      this.nz = 1;
      this.nzFast = 1;
      this.lastT = null;
    }

    /** @returns {object|null} normalised snapshot, or null while GeoFS is not ready */
    read(now) {
      const g = window.geofs;
      const inst = g && g.aircraft && g.aircraft.instance;
      const v = g && g.animation && g.animation.values;
      if (!inst || !v) return null;
      const lla = inst.llaLocation;
      if (!lla || !isNum(lla[0]) || !isNum(lla[1])) return null;
      const lat = lla[0], lon = lla[1];
      const altFt = pickNum(v, ['altitude']) ?? (isNum(lla[2]) ? lla[2] * M_TO_FT : null);
      if (altFt == null) return null;
      const altM = isNum(lla[2]) ? lla[2] : altFt * FT_TO_M;

      // Aircraft identity
      const rec = inst.aircraftRecord || {};
      const name = String(rec.name || (inst.definition && inst.definition.name) || 'Unknown aircraft');
      const key = (rec.id != null ? rec.id : name) + '|' + name;
      let aircraftChanged = false;
      if (this.aircraftKey !== key) {
        const first = this.aircraftKey === null;
        this.resetAll();
        this.aircraftKey = key;
        aircraftChanged = !first;
      }

      // Teleport / respawn detection
      let teleported = false;
      const last = this.hist[this.hist.length - 1];
      if (last) {
        const dtS = (now - last.t) / 1000;
        if (dtS > 0.05) {
          const d = haversineM(last.lat, last.lon, lat, lon);
          if (d > 2000 && d / dtS > 900) teleported = true;
        }
      }
      if (teleported) { this.hist = []; this.vsGuard.n = 0; }

      const dt = this.lastT == null ? 0.1 : clamp((now - this.lastT) / 1000, 0.001, 1);
      this.lastT = now;

      // Raw values
      const rawAgl = pickNum(v, ['haglFeet']) ??
        (isNum(v.groundElevationFeet) ? altFt - v.groundElevationFeet : null);
      const gcRaw = v.groundContact !== undefined ? v.groundContact : inst.groundContact;
      const gcKnown = gcRaw !== undefined && gcRaw !== null;
      const hdg = pickNum(v, ['heading360', 'heading']);
      const bank = pickNum(v, ['roll']);
      const gsGame = pickNum(v, ['groundSpeedKnt']);
      const iasGame = pickNum(v, ['kias', 'kcas', 'ias']);
      const vsGame = pickNum(v, ['climbrate']);
      const gp = pickNum(v, ['gearPosition']);
      const fl = pickNum(v, ['flapsValue', 'flapsPosition', 'flapsTarget']);
      const ab = pickNum(v, ['airbrakesPosition', 'airbrakesTarget']);
      const ctl = window.controls;
      const thr = pickNum(v, ['throttle']) ?? (ctl && isNum(ctl.throttle) ? ctl.throttle : null);
      const pb = toBool(v.parkingBrake !== undefined ? v.parkingBrake : ctl && ctl.parkingBrake);
      const ap = g.autopilot;
      const apOn = ap && typeof ap.on === 'boolean' ? ap.on : null;

      // Flap detent index, only when both the index and the detent list are readable
      let flapsText = null;
      const cf = ctl && ctl.flaps;
      const posIdx = cf && isNum(cf.position) ? cf.position : null;
      const stepsRaw = inst.definition && inst.definition.flapsSteps;
      const nSteps = Array.isArray(stepsRaw) ? stepsRaw.length : (isNum(stepsRaw) ? stepsRaw : null);
      if (posIdx != null && nSteps != null && Number.isInteger(posIdx) && posIdx >= 0 && posIdx <= nSteps) {
        flapsText = posIdx === 0 ? 'UP' : 'F' + posIdx;
      } else if (fl != null) {
        flapsText = fl > 0.02 ? 'EXT' : 'UP';
      }

      // Derived motion from the position history (used when game values are missing)
      let ref = null;
      for (let i = this.hist.length - 1; i >= 0; i--) {
        if (now - this.hist[i].t >= 800) { ref = this.hist[i]; break; }
      }
      if (!ref && this.hist.length && now - this.hist[0].t >= 400) ref = this.hist[0];
      let vsDer = null, gsDer = null;
      if (ref) {
        const dtS = (now - ref.t) / 1000;
        vsDer = ((altFt - ref.altFt) / dtS) * 60;
        gsDer = (haversineM(ref.lat, ref.lon, lat, lon) / dtS) * MS_TO_KT;
      }

      // Vertical speed with a unit sanity check against the derived value
      const G = this.vsGuard;
      if (vsGame != null && vsDer != null && Math.abs(vsDer) > 300) {
        G.game += Math.abs(vsGame); G.derived += Math.abs(vsDer); G.n++;
        if (G.n >= 30) {
          const r = G.game / G.derived;
          G.useDerived = r < 0.4 || r > 2.5;
          G.game = 0; G.derived = 0; G.n = 0;
        }
      }
      let vsFpm;
      if (vsGame != null && !G.useDerived) vsFpm = vsGame;
      else if (vsDer != null) vsFpm = vsDer;
      else vsFpm = vsGame ?? 0;

      const gsKt = gsGame ?? gsDer ?? 0;
      const iasKt = iasGame ?? gsKt;
      const onGround = gcKnown ? toBool(gcRaw) === true : (rawAgl != null ? rawAgl < 3 && gsKt < 200 : false);

      // Ground track (used for terrain look-ahead); falls back to heading at low speed
      let trackDeg = hdg;
      if (ref && gsDer != null && gsDer > 15) trackDeg = bearingDeg(ref.lat, ref.lon, lat, lon);

      // Radio altitude calibration: the aircraft reference point sits above the ground when parked
      if (rawAgl != null && onGround && gsKt < 5) {
        const target = clamp(rawAgl, 0, 30);
        this.offsetFt = this.offsetInit ? this.offsetFt * 0.9 + target * 0.1 : target;
        this.offsetInit = true;
      }
      const aglFt = rawAgl != null ? Math.max(0, rawAgl - this.offsetFt) : null;

      // Gear: learn which animation value means "down" while standing on the ground, and whether it ever moves
      if (onGround && gp != null && this.gearDownRef == null) {
        if (gp < 0.1) this.gearDownRef = 0;
        else if (gp > 0.9) this.gearDownRef = 1;
      }
      let gearDown = null;
      if (gp != null && this.gearDownRef != null) {
        const d = Math.abs(gp - this.gearDownRef);
        gearDown = d < 0.1 ? true : d > 0.6 ? false : null; // null = in transit
        if (d > 0.5) this.gearMoved = true;                   // proof the gear can retract
      }

      // Smoothed values, load factor
      this.vsAvg = ema(this.vsAvg, vsFpm, dt, 5);
      this.vsMid = ema(this.vsMid, vsFpm, dt, 2);
      const vsFps = vsFpm / 60;
      this.vsSm = ema(this.vsSm, vsFps, dt, 0.35);
      const az = this.vsSmPrev != null ? ((this.vsSm - this.vsSmPrev) / dt) * FT_TO_M : 0;
      this.vsSmPrev = this.vsSm;
      if (hdg != null && last && last.hdg != null) {
        const rate = clamp(wrap180(hdg - last.hdg) / dt, -60, 60);
        this.hdgRate = ema(this.hdgRate, rate, dt, 0.7);
      }
      const aLat = (gsKt / MS_TO_KT) * rad(this.hdgRate);
      const nzInst = Math.hypot(1 + az / G0, aLat / G0);
      this.nz = ema(this.nz, nzInst, dt, 0.5);
      this.nzFast = ema(this.nzFast, nzInst, dt, 0.15);

      this.hist.push({ t: now, lat, lon, altFt, hdg });
      while (this.hist.length > 40 || (this.hist.length > 2 && now - this.hist[0].t > 3000)) this.hist.shift();

      return {
        t: now, dt, aircraftKey: key, aircraftName: name, aircraftChanged, teleported,
        lat, lon, altFt, altM, aglFt, onGround,
        iasKt, gsKt, vsFpm, vsAvgFpm: this.vsAvg, vsMidFpm: this.vsMid, headingDeg: hdg, trackDeg, bankDeg: bank,
        nz: this.nz, nzFast: this.nzFast,
        throttle: thr == null ? 0 : thr,
        gearDown, gearMoved: this.gearMoved,
        flapsOut: fl == null ? null : fl > 0.02, flapsText, spoilerOut: ab == null ? null : ab > 0.1,
        parkingBrake: pb, autopilot: apOn,
        caps: {
          agl: rawAgl != null, ias: iasGame != null, vs: vsGame != null, gear: gp != null,
          gearLearned: this.gearDownRef != null, flaps: fl != null, spoilers: ab != null,
          bank: bank != null, throttle: thr != null, heading: hdg != null, groundContact: gcKnown,
          autopilot: apOn != null,
          vsSource: G.useDerived || vsGame == null ? 'derived' : 'game',
        },
      };
    }
  }

  /* ==========================================================================
   * 4. Flight phase state machine
   * ======================================================================== */
  class PhaseMachine {
    constructor(bus) { this.bus = bus; this.reset(); }

    reset() {
      this.phase = null;
      this.since = 0;
      this.airborne = null;
      this.lastRaw = null;
      this.rawSince = 0;
      this.airborneSince = 0;
      this.lastTouchdownT = -1e9;
      this.lastAirVs = 0;
      this.maxAgl = 0;
      this.timers = {};
    }

    held(key, cond, now, ms) {
      if (!cond) { this.timers[key] = null; return false; }
      if (this.timers[key] == null) this.timers[key] = now;
      return now - this.timers[key] >= ms;
    }

    _set(to, now) {
      if (this.phase === to) return;
      const from = this.phase;
      this.phase = to;
      this.since = now;
      this.timers = {};
      this.bus.emit('phase', { from, to, t: now });
    }

    _init(s, now) {
      this.lastRaw = s.onGround;
      this.rawSince = now;
      this.airborne = !s.onGround;
      this.since = now;
      let p;
      if (s.onGround) p = s.gsKt < 2 ? PHASE.PARKED : PHASE.TAXI;
      else {
        this.airborneSince = now;
        const agl = s.aglFt, vs = s.vsAvgFpm;
        if (agl != null && agl < 3000) p = vs < -150 ? PHASE.APPROACH : PHASE.CLIMB;
        else p = vs > 500 ? PHASE.CLIMB : vs < -500 ? PHASE.DESCENT : PHASE.CRUISE;
      }
      this.phase = p;
      this.bus.emit('phase', { from: null, to: p, t: now });
    }

    update(s, now) {
      if (this.airborne === null) { this._init(s, now); return this.phase; }

      const raw = s.onGround;
      if (raw !== this.lastRaw) { this.lastRaw = raw; this.rawSince = now; }
      const stable = now - this.rawSince;
      if (!raw) this.lastAirVs = s.vsFpm;

      if (this.airborne && raw && stable >= 150) {
        const bounce = now - this.lastTouchdownT < 6000;
        const airTimeS = (now - this.airborneSince) / 1000;
        this.airborne = false;
        this.lastTouchdownT = now;
        this.bus.emit('touchdown', { t: now, vsFpm: this.lastAirVs, gsKt: s.gsKt, nzFast: s.nzFast, bounce, airTimeS });
        this._set(s.gsKt > 30 ? PHASE.ROLLOUT : PHASE.TAXI, now);
      } else if (!this.airborne && !raw && stable >= 300) {
        this.airborne = true;
        this.airborneSince = now;
        if (this.phase === PHASE.ROLLOUT && now - this.lastTouchdownT < 6000) {
          this.bus.emit('bounce', { t: now });
          this._set(PHASE.LANDING, now);
        } else {
          this.maxAgl = 0;
          this.bus.emit('liftoff', { t: now, iasKt: s.iasKt, gsKt: s.gsKt, vsFpm: s.vsFpm });
          this._set(PHASE.CLIMB, now);
        }
      }

      if (this.airborne) this._air(s, now); else this._ground(s, now);
      return this.phase;
    }

    _descentTarget(agl) { return agl != null && agl < 3000 ? PHASE.APPROACH : PHASE.DESCENT; }

    _air(s, now) {
      const agl = s.aglFt, vsA = s.vsAvgFpm, p = this.phase;
      if (agl != null) this.maxAgl = Math.max(this.maxAgl, agl);

      if ((p === PHASE.APPROACH || p === PHASE.LANDING) && agl != null && agl > 80 &&
          this.held('ga', vsA > 400, now, 3000)) {
        this.bus.emit('goaround', { t: now });
        this._set(PHASE.CLIMB, now);
        return;
      }
      switch (p) {
        case PHASE.CLIMB:
          if (this.held('toDesc', vsA < -500, now, 6000)) this._set(this._descentTarget(agl), now);
          else if (this.held('toCruise', Math.abs(vsA) < 250 && agl != null && agl > 3000, now, 25000)) this._set(PHASE.CRUISE, now);
          break;
        case PHASE.CRUISE:
          if (this.held('toDesc', vsA < -500, now, 6000)) this._set(this._descentTarget(agl), now);
          else if (this.held('toClimb', vsA > 600, now, 8000)) this._set(PHASE.CLIMB, now);
          break;
        case PHASE.DESCENT:
          if (agl != null && agl < 3000 && (vsA < -100 || s.gearDown === true)) this._set(PHASE.APPROACH, now);
          else if (this.held('toCruise', Math.abs(vsA) < 250 && agl != null && agl > 3000, now, 25000)) this._set(PHASE.CRUISE, now);
          else if (this.held('toClimb', vsA > 600, now, 8000)) this._set(PHASE.CLIMB, now);
          break;
        case PHASE.APPROACH:
          if (agl != null && agl <= 50 && s.vsFpm < 100) this._set(PHASE.LANDING, now);
          break;
        case PHASE.TAXI: case PHASE.PARKED: case PHASE.TAKEOFF: case PHASE.ROLLOUT:
          // Left the ground without a liftoff event (e.g. mid-air respawn): resynchronise.
          this._set(PHASE.CLIMB, now);
          break;
        default: break;
      }
    }

    _ground(s, now) {
      const gs = s.gsKt, thr = s.throttle;
      const canTakeoff = thr >= 0.75 && gs >= 15 && now - this.lastTouchdownT > 30000;
      switch (this.phase) {
        case PHASE.PARKED:
          if (canTakeoff) this._set(PHASE.TAKEOFF, now);
          else if (this.held('moving', gs >= 3, now, 1000)) this._set(PHASE.TAXI, now);
          break;
        case PHASE.TAXI:
          if (canTakeoff) this._set(PHASE.TAKEOFF, now);
          else if (this.held('stopped', gs < 1, now, 10000)) this._set(PHASE.PARKED, now);
          break;
        case PHASE.TAKEOFF:
          if (this.held('abort', thr < 0.3, now, 2000) || gs < 5) this._set(PHASE.TAXI, now);
          break;
        case PHASE.ROLLOUT:
          if (this.held('slow', gs < 30, now, 1000)) this._set(PHASE.TAXI, now);
          break;
        default:
          // Airborne phase while on the ground (state mismatch): recover.
          this._set(gs < 2 ? PHASE.PARKED : gs > 30 ? PHASE.ROLLOUT : PHASE.TAXI, now);
          break;
      }
    }
  }

  /* ==========================================================================
   * 5. Audio: MP3 clips from GitHub, played through a Web Audio cockpit-speaker DSP chain.
   *    Three priority bands, interruption, stale-item purging.
   *    A spoken phrase whose clip is missing is read by the browser's speech engine (optional fallback).
   * ======================================================================== */
  const REPO_RAW_BASE = "https://raw.githubusercontent.com/ismailovisroilzhon-aloliz/GeoFS-Civil-Aviation-Realism-Suite/main/audio";
  const AUDIO_VERSION = '1'; // bump after replacing mp3 files so browsers refetch them

  /** Must match the voice clip generator: lower-case, apostrophes removed, other characters become "-". */
  const slugify = (t) => String(t).toLowerCase().replace(/['\u2019]/g, '').replace(/[^a-z0-9]+/g, '-').replace(/^-+|-+$/g, '');

  /** Every spoken phrase the suite can say. File name = slugify(text) + '.mp3'. */
  const VOICE_PHRASES = [
    // callouts
    'Eighty knots', 'V one', 'Rotate', 'Positive rate', 'Minimums', 'Approaching minimums',
    'One thousand', 'Two hundred', 'Retard',
    // GPWS
    'Pull up', 'Sink rate', "Don't sink", 'Too low, gear', 'Too low, flaps', 'Too low, terrain',
    'Bank angle', 'Terrain, terrain', 'Terrain, pull up', 'Gear up',
    // configuration, approach
    'Configuration, parking brake', 'Configuration, spoilers', 'Configuration, flaps',
    'Stabilised', 'Not stabilised',
    // TCAS
    'Climb, climb now', 'Descend, descend now', 'Maintain vertical speed, maintain', 'Clear of conflict', 'Traffic, traffic',
  ];

  /** Sound effects you download yourself. `gain` trims a loud or quiet file (1 = unchanged). */
  const SFX = {
    whoop:    { file: 'whoop.mp3',          gain: 1.0 }, // GPWS "whoop whoop" before PULL UP, TCAS RA
    gearhorn: { file: 'gear-horn.mp3',      gain: 1.0 }, // landing-gear warning horn
    caution:  { file: 'caution-chime.mp3',  gain: 1.0 }, // soft caution chime (terrain caution, config)
    pa:       { file: 'pa-chime.mp3',       gain: 0.9 }, // cabin chime (Cabin PA option)
    seatbelt: { file: 'seatbelt-ding.mp3',  gain: 0.9 }, // seat-belt sign ding
    click:    { file: 'switch-click.mp3',   gain: 0.7 }, // spoiler arm click
  };

  /** Cockpit speaker DSP (Web Audio only, no WebGL): band-limit, mid presence, compressor, make-up gain. */
  const DSP = {
    voiceHighpass: 330, voiceLowpass: 3800, voicePresenceHz: 1700, voicePresenceDb: 3,
    sfxHighpass: 180, sfxLowpass: 7000,
    compThreshold: -22, compKnee: 10, compRatio: 6, compAttack: 0.003, compRelease: 0.18,
    makeup: 1.6,
  };

  /** 3 = critical warnings, 2 = flight operation callouts, 1 = system notifications. */
  const band = (p) => (p >= 80 ? 3 : p >= 40 ? 2 : 1);

  class AudioManager {
    constructor(settings, bus) {
      this.settings = settings;
      this.bus = bus;
      this.configured = !/[<>]/.test(REPO_RAW_BASE);
      this.ctx = null;
      this.voiceIn = null;
      this.sfxIn = null;
      this.master = null;
      this.queue = [];
      this.current = null;
      this.now = performance.now();
      this.cache = new Map();     // file -> AudioBuffer
      this.loading = new Map();   // file -> Promise
      this.failed = new Map();    // file -> performance.now() of the failure
      this.lastError = '';
      this.preloadStarted = false;
      this.dropped = [];          // recent items that never played, with the reason
      this.synth = window.speechSynthesis || null;
      this.voices = [];
      this.voicePick = undefined;
      this._onVoices = () => { this.voices = this.synth ? this.synth.getVoices() : []; this.voicePick = undefined; };
      if (this.synth) {
        this._onVoices();
        try { this.synth.addEventListener('voiceschanged', this._onVoices); } catch (_) { /* ignore */ }
      }
      const names = new Set(VOICE_PHRASES.map((t) => slugify(t) + '.mp3'));
      for (const k of Object.keys(SFX)) names.add(SFX[k].file);
      this.allClips = Array.from(names);
    }

    setTime(now) { this.now = now; }

    /** REPO_RAW_BASE may or may not end with a slash: always join with exactly one. */
    _url(file) { return REPO_RAW_BASE.replace(/\/+$/, '') + '/' + encodeURIComponent(file) + '?v=' + AUDIO_VERSION; }

    _canSpeak() {
      return !!(this.settings.get('speechFallback') && this.synth && typeof SpeechSynthesisUtterance !== 'undefined');
    }

    _drop(item, reason) {
      this.dropped.push({ key: item.key, reason, t: Math.round(this.now) });
      if (this.dropped.length > 30) this.dropped.shift();
    }

    _ensureCtx() {
      if (this.ctx) return this.ctx;
      const AC = window.AudioContext || window.webkitAudioContext;
      if (!AC) return null;
      const ctx = new AC();
      const filt = (type, f, q) => { const b = ctx.createBiquadFilter(); b.type = type; b.frequency.value = f; if (q != null) b.Q.value = q; return b; };
      // voice: highpass -> presence peak -> lowpass
      const vHp = filt('highpass', DSP.voiceHighpass, 0.7);
      const vPk = filt('peaking', DSP.voicePresenceHz, 0.9); vPk.gain.value = DSP.voicePresenceDb;
      const vLp = filt('lowpass', DSP.voiceLowpass, 0.7);
      vHp.connect(vPk); vPk.connect(vLp);
      // effects: wider band
      const sHp = filt('highpass', DSP.sfxHighpass, 0.7);
      const sLp = filt('lowpass', DSP.sfxLowpass, 0.7);
      sHp.connect(sLp);
      const comp = ctx.createDynamicsCompressor();
      comp.threshold.value = DSP.compThreshold; comp.knee.value = DSP.compKnee; comp.ratio.value = DSP.compRatio;
      comp.attack.value = DSP.compAttack; comp.release.value = DSP.compRelease;
      const makeup = ctx.createGain(); makeup.gain.value = DSP.makeup;
      const master = ctx.createGain(); master.gain.value = clamp(this.settings.get('volume'), 0, 1);
      vLp.connect(comp); sLp.connect(comp); comp.connect(makeup); makeup.connect(master); master.connect(ctx.destination);
      this.ctx = ctx; this.voiceIn = vHp; this.sfxIn = sHp; this.master = master;
      return ctx;
    }

    unlock() {
      try {
        const ctx = this._ensureCtx();
        if (ctx && ctx.state === 'suspended') ctx.resume();
        if (ctx) this._preload();
      } catch (_) { /* ignore */ }
    }

    async _preload() {
      if (this.preloadStarted || !this.configured || !this.ctx) return;
      this.preloadStarted = true;
      let i = 0;
      const worker = async () => { while (i < this.allClips.length) await this._load(this.allClips[i++]); };
      await Promise.all([worker(), worker(), worker(), worker()]);
    }

    /** @returns {Promise<AudioBuffer|null>} null when the file is missing or cannot be decoded */
    _load(file) {
      if (this.cache.has(file)) return Promise.resolve(this.cache.get(file));
      if (this.loading.has(file)) return this.loading.get(file);
      const failedAt = this.failed.get(file);
      if (failedAt != null && performance.now() - failedAt < 60000) return Promise.resolve(null);
      const ctx = this.ctx;
      if (!ctx || !this.configured) return Promise.resolve(null);
      const p = (async () => {
        try {
          const res = await fetch(this._url(file), { mode: 'cors' });
          if (!res.ok) throw new Error('HTTP ' + res.status);
          const buf = await ctx.decodeAudioData(await res.arrayBuffer());
          this.cache.set(file, buf);
          this.failed.delete(file);
          return buf;
        } catch (e) {
          this.failed.set(file, performance.now());
          this.lastError = `${file}: ${e && e.message ? e.message : e}`;
          reportError('audio:' + file, e);
          return null;
        } finally { this.loading.delete(file); }
      })();
      this.loading.set(file, p);
      return p;
    }

    status() {
      const total = this.allClips.length, loaded = this.cache.size;
      const missing = this.allClips.filter((f) => this.failed.has(f)).length;
      const running = !!this.ctx && this.ctx.state === 'running';
      const fb = this._canSpeak();
      let hint = '';
      if (!running) hint = 'Click anywhere or press a key to enable audio.';
      else if (!this.configured) hint = 'Clips off (REPO_RAW_BASE not set)' + (fb ? '; using browser speech.' : '.');
      else if (loaded + missing < total) hint = `Loading audio ${loaded}/${total}`;
      else if (missing) hint = `${missing} of ${total} audio files not found (${this.lastError})${fb ? '; missing voices use browser speech' : ''}. See GeoFSCivSuite.audioReport().`;
      return { ready: running && (this.configured || fb), hint, loaded, total, missing };
    }

    report() {
      const rows = this.allClips.map((file) => ({
        file, state: this.cache.has(file) ? 'loaded' : this.failed.has(file) ? 'MISSING' : 'pending', url: this._url(file),
      }));
      return { configured: this.configured, base: REPO_RAW_BASE, speechFallback: this._canSpeak(), lastError: this.lastError, rows, dropped: this.dropped.slice() };
    }

    /** o: { voice, priority, ttl, key, resumable, pre (SFX name) }. Plays slugify(text).mp3, else browser speech. */
    say(text, o = {}) {
      const voice = o.voice || 'gpws';
      const priority = o.priority ?? 50;
      this.bus.emit('spoken', { text, voice, priority });
      if (!this.settings.get('voice')) return;
      if (voice === 'pa') return; // cabin PA text is dynamic and has no clips: only its chime plays
      this._enqueue({
        type: 'voice', text, clip: slugify(text) + '.mp3', priority, ttl: o.ttl ?? 2500, born: this.now,
        key: o.key || text, resumable: !!o.resumable, pre: o.pre && SFX[o.pre] ? o.pre : null,
      });
    }

    chime(kind, o = {}) {
      if (!SFX[kind] || !this.settings.get('voice')) return;
      this._enqueue({
        type: 'sfx', kind, clip: SFX[kind].file, priority: o.priority ?? 20, ttl: o.ttl ?? 8000, born: this.now,
        key: 'chime:' + kind, resumable: false, pre: null,
      });
    }

    /** Drop queued (and stop playing) items whose key starts with the prefix. */
    purge(prefix) {
      this.queue = this.queue.filter((q) => !q.key.startsWith(prefix));
      if (this.current && this.current.key.startsWith(prefix)) {
        this._interrupt();
        this.pump();
      }
    }

    _enqueue(item) {
      if (this.queue.some((q) => q.key === item.key)) { this._drop(item, 'duplicate (queued)'); return; }
      if (this.current && this.current.key === item.key && this.now - this.current.born < 800) { this._drop(item, 'duplicate (playing)'); return; }
      // A critical warning makes queued operational callouts stale: drop them (resumable items are kept).
      if (band(item.priority) === 3) {
        const keep = [];
        for (const q of this.queue) { if (band(q.priority) === 3 || q.resumable) keep.push(q); else this._drop(q, 'flushed by critical'); }
        this.queue = keep;
      }
      this.queue.push(item);
      if (this.queue.length > 8) {
        this.queue.sort((a, b) => b.priority - a.priority || a.born - b.born);
        for (const q of this.queue.slice(8)) this._drop(q, 'queue full');
        this.queue.length = 8;
      }
      this.pump();
    }

    pump() {
      const live = [];
      for (const q of this.queue) { if (this.now - q.born <= q.ttl) live.push(q); else this._drop(q, 'expired'); }
      this.queue = live;
      if (!this.queue.length) return;
      this.queue.sort((a, b) => b.priority - a.priority || a.born - b.born);
      if (this.current) {
        const n = this.queue[0], c = this.current;
        const bn = band(n.priority), bc = band(c.priority);
        const interrupt = bn > bc || (bn === bc && n.priority >= c.priority + (bn === 3 ? 5 : 15));
        if (interrupt) this._interrupt(); else return;
      }
      const next = this.queue.shift();
      if (next) this._play(next);
    }

    _stopNodes(item) {
      if (item.speakTimer) { clearTimeout(item.speakTimer); item.speakTimer = null; }
      if (item.speaking) {
        item.speaking = false;
        try { if (this.synth) this.synth.cancel(); } catch (_) { /* ignore */ }
      }
      const ctx = this.ctx;
      if (!ctx || !item.nodes) return;
      for (const n of item.nodes) {
        try { n.g.gain.setTargetAtTime(0, ctx.currentTime, 0.008); n.src.stop(ctx.currentTime + 0.05); } catch (_) { /* ignore */ }
      }
      item.nodes = null;
    }

    _interrupt() {
      const cur = this.current;
      if (!cur) return;
      this.current = null;
      if (cur.watchdog) clearTimeout(cur.watchdog);
      this._stopNodes(cur);
      if (cur.resumable && this.now - cur.born < cur.ttl) this.queue.push(cur);
    }

    _start(buf, gain, dest, when) {
      const ctx = this.ctx;
      const src = ctx.createBufferSource();
      src.buffer = buf;
      const g = ctx.createGain();
      g.gain.value = gain;
      src.connect(g); g.connect(dest);
      src.start(when);
      return { src, g };
    }

    _pickVoice() {
      if (this.voicePick !== undefined) return this.voicePick;
      const en = this.voices.filter((v) => /^en/i.test(v.lang));
      const pool = en.length ? en : this.voices;
      let pick = null;
      if (pool.length) {
        pick = pool.find((v) => /david|daniel|alex|mark|\bmale\b|guy|ryan|george/i.test(v.name)) || pool.find((v) => v.default) || pool[0];
      }
      this.voicePick = pick;
      return pick;
    }

    _speak(item, finish) {
      try {
        const u = new SpeechSynthesisUtterance(item.text);
        u.lang = 'en-US';
        u.volume = clamp(this.settings.get('volume'), 0, 1);
        u.rate = 1.1;
        u.pitch = 0.9;
        const voice = this._pickVoice();
        if (voice) u.voice = voice;
        const end = () => { item.speaking = false; finish(); };
        u.onend = end;
        u.onerror = end;
        item.speaking = true;
        if (this.synth.paused) this.synth.resume();
        this.synth.speak(u);
      } catch (_) { item.speaking = false; finish(); }
    }

    _play(item) {
      this.current = item;
      const finish = () => {
        if (this.current !== item) return;
        clearTimeout(item.watchdog);
        this._stopNodes(item);
        this.current = null;
        this.pump();
      };
      const ctx = this._ensureCtx();
      if (!ctx || ctx.state !== 'running') {
        this._drop(item, 'audio locked (no user gesture yet)');
        finish();
        return;
      }
      item.watchdog = setTimeout(() => { this._drop(item, 'timeout'); finish(); }, 12000);
      const preDef = item.pre ? SFX[item.pre] : null;
      Promise.all([preDef ? this._load(preDef.file) : null, this._load(item.clip)]).then(([preBuf, mainBuf]) => {
        if (this.current !== item) return;                       // interrupted or cancelled while loading
        if (this.now - item.born > item.ttl) { this._drop(item, 'stale after load'); finish(); return; }
        const speakIt = !mainBuf && item.type === 'voice' && this._canSpeak();
        if (!preBuf && !mainBuf && !speakIt) { this._drop(item, 'clip missing: ' + item.clip); finish(); return; }
        this.master.gain.setTargetAtTime(clamp(this.settings.get('volume'), 0, 1), ctx.currentTime, 0.01);
        const t0 = ctx.currentTime + 0.02;
        const nodes = [];
        let tMain = t0, endAt = t0;
        if (preBuf) {
          nodes.push(this._start(preBuf, preDef.gain, this.sfxIn, t0));
          tMain = t0 + Math.max(0, preBuf.duration - 0.1);
          endAt = t0 + preBuf.duration;
        }
        if (mainBuf) {
          if (item.type === 'sfx') nodes.push(this._start(mainBuf, SFX[item.kind].gain, this.sfxIn, t0));
          else nodes.push(this._start(mainBuf, 1, this.voiceIn, tMain));
          endAt = Math.max(endAt, (item.type === 'sfx' ? t0 : tMain) + mainBuf.duration);
        }
        item.nodes = nodes;
        clearTimeout(item.watchdog);
        if (speakIt) {
          // The MP3 for this phrase is missing: read it with the browser's speech engine after the lead-in sound.
          const delayMs = preBuf ? Math.max(0, preBuf.duration * 1000 - 100) : 0;
          item.watchdog = setTimeout(finish, delayMs + 2500 + item.text.length * 100);
          const run = () => { item.speakTimer = null; if (this.current === item) this._speak(item, finish); };
          if (delayMs > 0) item.speakTimer = setTimeout(run, delayMs); else run();
          return;
        }
        item.watchdog = setTimeout(finish, Math.max(50, (endAt - ctx.currentTime) * 1000 + 120));
      });
    }

    cancelAll() {
      this.queue = [];
      if (this.current) {
        clearTimeout(this.current.watchdog);
        this._stopNodes(this.current);
      }
      this.current = null;
    }

    destroy() {
      this.cancelAll();
      if (this.synth) { try { this.synth.removeEventListener('voiceschanged', this._onVoices); } catch (_) { /* ignore */ } }
      if (this.ctx) { try { this.ctx.close(); } catch (_) { /* ignore */ } }
      this.ctx = null;
    }
  }

  /* ==========================================================================
   * 6. Scoring and passenger comfort
   * ======================================================================== */
  class Scoring {
    constructor(bus) { this.bus = bus; this.reset(); }

    reset() {
      this.flight = 100;
      this.comfort = 100;
      this.comfortReason = '';
      this.items = [];
      this.cool = new Map();
    }

    penalty(key, pts, reason, now, cooldownMs = 20000) {
      const last = this.cool.get(key);
      if (last != null && now - last < cooldownMs) return false;
      this.cool.set(key, now);
      this.flight = Math.max(0, this.flight - pts);
      this.items.push({ at: Date.now(), reason, pts });
      if (this.items.length > 200) this.items.shift();
      this.bus.emit('penalty', { reason, pts });
      return true;
    }

    comfortHit(pts, reason) {
      this.comfort = clamp(this.comfort - pts, 0, 100);
      if (reason) this.comfortReason = reason;
    }

    comfortLabel() {
      const c = this.comfort;
      return c >= 90 ? 'Delighted' : c >= 75 ? 'Comfortable' : c >= 55 ? 'Uneasy' : c >= 35 ? 'Unhappy' : 'Angry';
    }

    /** Continuous passenger-comfort model; also records flight-score deductions. */
    observe(s, phase, dt, now) {
      let rate = 0, reason = '';
      const air = !s.onGround;
      if (air && s.bankDeg != null && Math.abs(s.bankDeg) > 32) {
        rate += 3; reason = 'Steep bank';
        this.penalty('bank', 1, `Bank angle ${Math.round(Math.abs(s.bankDeg))}°`, now, 20000);
      }
      if (air && s.aglFt != null && s.aglFt > 30 && (s.nz > 1.5 || s.nz < 0.5)) {
        rate += 4; reason = 'Heavy G-load';
        this.penalty('gload', 1, `G-load ${s.nz.toFixed(1)}`, now, 20000);
      }
      if (phase === PHASE.TAXI && s.gsKt > 30) {
        rate += 1.5; reason = 'Taxiing too fast';
        this.penalty('taxi', 1, `Taxi speed ${Math.round(s.gsKt)} kt`, now, 30000);
      }
      if (air && s.iasKt > 250 && s.altFt < 10000 && (s.aglFt == null || s.aglFt > 1500)) {
        rate += 0.6; reason = 'Over 250 kt below 10,000 ft';
        this.penalty('spd250', 2, 'Over 250 kt below 10,000 ft', now, 30000);
      }
      if (rate > 0) {
        this.comfort = clamp(this.comfort - rate * dt, 0, 100);
        this.comfortReason = reason;
      } else {
        this.comfort = clamp(this.comfort + 0.15 * dt, 0, 100);
        if (this.comfort > 99.5) this.comfortReason = '';
      }
    }
  }

  /* ==========================================================================
   * 7. Voice callouts: takeoff speeds, radio altitude, minimums, retard
   * ======================================================================== */
  // The game already announces most radio-altitude numbers, so only these are spoken (set to [] to drop them too).
  // "Minimums", "Approaching minimums" and "Retard" are separate and stay.
  const ALT_CALLS = [1000, 200];
  const ALT_WORDS = { 1000: 'One thousand', 200: 'Two hundred' };

  class Callouts {
    constructor(d) { this.audio = d.audio; this.settings = d.settings; this.vspeeds = d.vspeeds; this.reset(); }

    reset() {
      this.prevAgl = null;
      this.armed = new Map(ALT_CALLS.map((t) => [t, true]));
      this.dhApproachArmed = true;
      this.dhArmed = true;
      this.retard1 = false;
      this.retard2 = false;
      this.onTakeoffStart();
      this.posArmed = false;   // positive rate only after a real liftoff or go-around
      this.posSince = null;
      this.posArmT = 0;
    }

    onTakeoffStart() { this.sp = { eighty: false, v1: false, vr: false }; }

    /** Called on liftoff and on go-around. */
    armPosRate(now) { this.posArmed = true; this.posSince = null; this.posArmT = now; }

    say(text, priority, key, ttl = 1500) {
      this.audio.say(text, { voice: 'gpws', priority, key, ttl });
    }

    tick(s, phase, now) {
      const agl = s.aglFt;
      if (!this.settings.get('callouts')) { this.prevAgl = agl; return; }
      const strict = this.settings.get('strictAirliner');

      if (phase === PHASE.TAKEOFF && s.onGround) {
        const sp = this.vspeeds.get(s.aircraftKey);
        const ias = s.iasKt;
        const v1Due = !this.sp.v1 && sp.v1 > 0 && ias >= sp.v1;
        const vrDue = !this.sp.vr && sp.vr > 0 && ias >= sp.vr;
        if (!this.sp.eighty && ias >= 80 && (strict || sp.vr >= 100)) {
          this.sp.eighty = true;
          if (!v1Due && !vrDue) this.say('Eighty knots', 60, 'c:80'); // skip when already past V1: stale
        }
        if (v1Due) {
          this.sp.v1 = true;
          if (!vrDue) this.say('V one', 62, 'c:v1');
        }
        if (vrDue) { this.sp.vr = true; this.say('Rotate', 62, 'c:vr'); }
      }

      // Positive rate: armed by a real liftoff, needs ~1 s of sustained climb above 15 ft radio altitude
      if (this.posArmed) {
        if (s.onGround || (agl != null && agl > 1500) || now - this.posArmT > 60000) {
          if (agl != null && agl > 1500) this.posArmed = false; // too late to be meaningful
          this.posSince = null;
        } else if (strict && phase === PHASE.CLIMB && now - this.posArmT >= 1500 &&
                   agl != null && agl > 15 && s.vsFpm > 200) {
          if (this.posSince == null) this.posSince = now;
          if (now - this.posSince >= 1000) {
            this.posArmed = false;
            this.say('Positive rate', 55, 'c:posrate', 2500);
          }
        } else {
          this.posSince = null;
        }
      }

      if (s.onGround || agl == null) { this.prevAgl = null; return; }
      const prev = this.prevAgl;
      this.prevAgl = agl;
      this._rearm(agl);
      if (prev == null) return;

      const inApproach = phase === PHASE.APPROACH || phase === PHASE.LANDING;
      const dh = this.settings.get('decisionHeight');

      if (inApproach && dh > 0) {
        if (this.dhArmed && prev > dh && agl <= dh) {
          this.dhArmed = false; this.dhApproachArmed = false;
          this.say('Minimums', 66, 'c:min', 2000);
        } else if (this.dhApproachArmed && prev > dh + 100 && agl <= dh + 100) {
          this.dhApproachArmed = false;
          this.say('Approaching minimums', 64, 'c:appmin', 2000);
        }
      }
      if (inApproach) {
        for (const t of ALT_CALLS) {
          if (!this.armed.get(t) || !(prev > t && agl <= t)) continue;
          this.armed.set(t, false);
          if (dh > 0 && Math.abs(t - dh) <= 5) continue; // "Minimums" replaces the number
          this.say(ALT_WORDS[t], 60, 'c:alt' + t);
        }
        if (strict) {
          const thr = s.throttle;
          if (!this.retard1 && agl <= 25 && s.vsFpm < -50 && thr > 0.15) {
            this.retard1 = true; this.say('Retard', 70, 'c:ret1', 1000);
          } else if (this.retard1 && !this.retard2 && agl <= 12 && s.vsFpm < -30 && thr > 0.15) {
            this.retard2 = true; this.say('Retard', 70, 'c:ret2', 1000);
          }
        }
      }
    }

    _rearm(agl) {
      for (const t of ALT_CALLS) {
        if (!this.armed.get(t) && agl > t + Math.max(30, t * 0.25)) this.armed.set(t, true);
      }
      const dh = this.settings.get('decisionHeight');
      if (agl > dh + 250) { this.dhArmed = true; this.dhApproachArmed = true; }
      if (agl > 60) { this.retard1 = false; this.retard2 = false; }
    }
  }

  /* ==========================================================================
   * 8. GPWS (modes 1-4), predictive terrain awareness, takeoff gear-up warning,
   *    takeoff configuration warning, stabilised-approach monitor
   * ======================================================================== */
  const sinkCautionLimit = (agl) => 1200 + 0.8 * agl; // fpm

  /**
   * Terrain elevation source. GeoFS does not document a terrain API, so this tries two candidates
   * (geofs.getGroundAltitude and the Cesium globe height) and ACCEPTS one only after it agrees with
   * GeoFS' own ground-relative altitude at the aircraft position (constant offset, e.g. geoid, is
   * removed). If nothing validates, forward terrain prediction stays off and the trend logic is used.
   */
  class TerrainProbe {
    constructor() { this.modes = ['groundAlt', 'globe']; this.reset(); }

    reset() {
      this.modeIdx = 0;
      this.valid = false;
      this.exhausted = false;
      this.delta = 0;
      this.deltas = [];
      this.lastCheck = -1e9;
      this.badRun = 0;
      this.lite = false;
      this.status = 'unchecked';
    }

    /** @returns {number|null|undefined} metres; null = no data yet; undefined = API absent */
    _raw(lat, lon) {
      const mode = this.modes[this.modeIdx];
      const g = window.geofs;
      try {
        if (mode === 'groundAlt') {
          if (!g || typeof g.getGroundAltitude !== 'function') return undefined;
          const r = g.getGroundAltitude(lat, lon);
          if (isNum(r)) return r;
          if (r && typeof r === 'object') {
            if (Array.isArray(r.location) && isNum(r.location[2])) return r.location[2];
            const h = pickNum(r, ['altitude', 'height', 'alt']);
            if (h != null) return h;
          }
          return null;
        }
        const C = window.Cesium;
        const globe = g && g.api && g.api.viewer && g.api.viewer.scene && g.api.viewer.scene.globe;
        if (!C || !globe || typeof globe.getHeight !== 'function' || !C.Cartographic) return undefined;
        const h = globe.getHeight(C.Cartographic.fromDegrees(lon, lat));
        return isNum(h) ? h : null;
      } catch (_) { return null; }
    }

    _nextMode() {
      this.modeIdx++;
      this.deltas = [];
      this.valid = false;
      if (this.modeIdx >= this.modes.length) { this.exhausted = true; this.status = 'unavailable'; }
    }

    /** Validate (at most once per second) and report whether forward sampling can be trusted. */
    ready(s, now) {
      if (this.exhausted) return false;
      if (s.aglFt == null) { this.status = 'needs radio altitude'; return false; }
      if (now - this.lastCheck < 1000) return this.valid;
      this.lastCheck = now;
      const raw = this._raw(s.lat, s.lon);
      if (raw === undefined) { this._nextMode(); return false; }
      if (raw === null) { this.status = 'no terrain data'; return this.valid; }
      const truth = s.altM - s.aglFt * FT_TO_M; // ground elevation implied by GeoFS' own radio altitude
      const d = raw - truth;
      if (this.valid) {
        if (Math.abs(d - this.delta) > 80) {
          if (++this.badRun >= 5) { this.valid = false; this.deltas = []; this.badRun = 0; this.status = 'lost validation'; }
        } else {
          this.badRun = 0;
          this.delta = this.delta * 0.95 + d * 0.05;
        }
        return this.valid;
      }
      this.deltas.push(d);
      if (this.deltas.length > 4) this.deltas.shift();
      if (this.deltas.length === 4) {
        const mean = this.deltas.reduce((a, b) => a + b, 0) / 4;
        if (this.deltas.every((x) => Math.abs(x - mean) < 40)) {
          this.valid = true; this.delta = mean; this.badRun = 0;
          this.status = 'validated:' + this.modes[this.modeIdx];
        } else {
          this.status = 'source disagrees with GeoFS ground height';
          this.deltas.shift();
          this.fail = (this.fail || 0) + 1;
          if (this.fail >= 12) { this.fail = 0; this._nextMode(); }
        }
      } else this.status = 'validating';
      return this.valid;
    }

    /** Terrain elevation (m, same frame as the aircraft altitude) or null. */
    sample(lat, lon) {
      const r = this._raw(lat, lon);
      return isNum(r) ? r - this.delta : null;
    }
  }

  /**
   * Terrain awareness with a threat-level state machine.
   *   Level 0 clear, 1 "Terrain, terrain" (caution), 2 "Terrain, pull up", 3 "Pull up".
   * Inputs:
   *   (a) forward look-ahead along the ground track when the terrain probe validates;
   *   (b) radio-altitude trend (always available): terrain closure is only accepted when the terrain
   *       itself is rising (terrRate = V/S - dAGL/dt), so a plain sink rate stays Mode 1's job.
   * Levels escalate quickly, de-escalate only after a hold (hysteresis) and repeat at fixed intervals.
   */
  const TERRAIN_REPEAT_MS = { 1: 5000, 2: 3200, 3: 1800 };

  class TerrainAwareness {
    constructor(gpws) { this.gpws = gpws; this.settings = gpws.settings; this.audio = gpws.audio; this.probe = new TerrainProbe(); this.reset(); }

    reset() {
      this.level = 0;
      this.up = null;
      this.down = null;
      this.downMax = 0;
      this.lastSayAt = -1e9;
      this.lastScan = -1e9;
      this.fwd = null;
      this.trend = null;
      this.aglHist = [];
      this.probe.reset();
    }

    mode() {
      if (!this.settings.get('terrainAhead')) return 'TREND';
      return this.probe.valid ? 'FWD' : 'TREND';
    }

    _clear(silent) {
      if (this.level > 0 && !silent) this.gpws.bus.emit('log', { text: 'Terrain clear' });
      this.level = 0; this.up = null; this.down = null; this.downMax = 0;
      this.audio.purge('g:terrain');
      this.audio.purge('g:pullup');
    }

    /** On the ground or below the operating floor: drop any active state silently. */
    drop() {
      if (this.level > 0 || this.up || this.down) this._clear(true);
      this.fwd = null; this.trend = null; this.aglHist = [];
    }

    _trend(s, agl, now) {
      const h = this.aglHist;
      let ref = null;
      for (let i = h.length - 1; i >= 0; i--) { if (now - h[i].t >= 1000) { ref = h[i]; break; } }
      if (!ref) return { level: 0 };
      const aglRate = ((agl - ref.agl) / ((now - ref.t) / 1000)) * 60; // fpm, negative = closing
      const terrRate = s.vsMidFpm - aglRate;                             // fpm the ground is rising
      if (agl < 100 || agl > 2000 || aglRate > -500 || terrRate < 400) return { level: 0 };
      const tti = agl / (-aglRate / 60);
      return { level: tti < 8 ? 3 : tti < 14 ? 2 : tti < 22 ? 1 : 0, tti, terrRate };
    }

    _forward(s, phase, now) {
      const p = this.probe;
      if (!p.ready(s, now)) return null;
      const trk = isNum(s.trackDeg) ? s.trackDeg : s.headingDeg;
      if (!isNum(trk)) return null;
      const t0 = performance.now();
      const gsM = s.gsKt / MS_TO_KT;
      const here = s.altM - s.aglFt * FT_TO_M;
      const vsm = (s.vsMidFpm * FT_TO_M) / 60;
      const vsPred = vsm > 0 ? vsm * 0.5 : vsm;       // do not rely on the full current climb rate
      const landingCfg = s.gearDown === true && s.flapsOut !== false;
      const mocM = (landingCfg ? 100 : 300) * FT_TO_M;
      const lateral = p.lite ? [0] : [0, -6, 6];
      let level = 0, minClrM = Infinity, tHit = null, riseM = 0, valid = 0, total = 0;
      for (const T of [6, 12, 20, 30, 45]) {
        const d = Math.min(gsM * T, 25000);
        let terr = -Infinity;
        for (const ang of lateral) {
          const pt = destPoint(s.lat, s.lon, trk + ang, d);
          const h = p.sample(pt.lat, pt.lon);
          total++;
          if (h != null) { valid++; if (h > terr) terr = h; }
        }
        if (terr === -Infinity) continue;
        const rise = terr - here;
        if (rise < 45) continue;                       // flat or falling ground ahead: not a terrain threat
        const c = s.altM + vsPred * T - terr;          // predicted clearance over the highest sample
        let L = 0;
        if (T <= 12 && c < 0) L = 3;
        else if ((T <= 25 && c < 0) || (T <= 12 && c < mocM * 0.67)) L = 2;
        else if ((T <= 45 && c < 0) || (T <= 25 && c < mocM) || (T <= 12 && c < mocM)) L = 1;
        if (L > level) level = L;
        if (L > 0 && c < minClrM) { minClrM = c; tHit = T; riseM = rise; }
      }
      const dtMs = performance.now() - t0;
      if (dtMs > 8) p.lite = true;
      if (total === 0 || valid / total < 0.5) return null;
      return { t: now, level, minClrFt: minClrM === Infinity ? null : Math.round(minClrM * M_TO_FT), tHit, riseFt: Math.round(riseM * M_TO_FT) };
    }

    tick(s, phase, now) {
      const agl = s.aglFt;
      if (s.onGround || agl == null || s.gsKt < 60 || agl < 30) { this.drop(); return; }
      this.aglHist.push({ t: now, agl });
      while (this.aglHist.length > 40 || (this.aglHist.length > 2 && now - this.aglHist[0].t > 4000)) this.aglHist.shift();

      this.trend = this._trend(s, agl, now);
      if (now - this.lastScan >= 600) {
        this.lastScan = now;
        this.fwd = this.settings.get('terrainAhead') ? this._forward(s, phase, now) : null;
      }
      const fw = this.fwd && now - this.fwd.t < 1500 ? this.fwd : null;
      let raw = Math.max(this.trend.level, fw ? fw.level : 0);
      // Normal landing configuration near the ground: terrain rising to the runway is expected.
      const landingCfg = s.gearDown === true && s.flapsOut !== false &&
        (phase === PHASE.APPROACH || phase === PHASE.LANDING) && agl < 500;
      if (landingCfg && raw > 1) raw = 1;
      this._update(raw, s, now);
    }

    _update(raw, s, now) {
      const L = this.level;
      if (raw > L) {
        if (!this.up || this.up.lvl !== raw) this.up = { lvl: raw, since: now };
        if (now - this.up.since >= (raw >= 3 ? 150 : 450)) { this._setLevel(raw, now, s); this.up = null; this.down = null; }
      } else this.up = null;

      if (this.level > 0 && raw < this.level) {
        if (this.down == null) { this.down = now; this.downMax = raw; }
        this.downMax = Math.max(this.downMax, raw);
        if (now - this.down >= 2500) { this._setLevel(this.downMax, now, s); this.down = null; }
      } else { this.down = null; }

      if (this.level > 0 && now - this.lastSayAt >= TERRAIN_REPEAT_MS[this.level]) this._speak(this.level, true, now);
    }

    _setLevel(n, now) {
      const prev = this.level;
      this.level = n;
      if (n === 0) { this._clear(false); return; }
      if (n > prev) {
        this.gpws.bus.emit('log', { text: n >= 3 ? 'Terrain: PULL UP' : n === 2 ? 'Terrain: TERRAIN, PULL UP' : 'Terrain: caution' });
        this._speak(n, false, now);
      } else if (n < prev) {
        if (n < 3) this.audio.purge('g:pullup');
        this.gpws.bus.emit('log', { text: `Terrain threat reduced to level ${n}` });
      }
    }

    _speak(level, repeat, now) {
      const g = this.gpws;
      this.lastSayAt = now;
      const pts = level === 3 ? 8 : level === 2 ? 5 : 2;
      if (level === 3) {
        g.lastSay.pullup = now;
        g.alert({ text: 'Pull up', level: 'warning', pri: 100, key: 'g:pullup', score: 'terr3', pts, pre: 'whoop', urgent: true, repeat, now, detail: 'Pull up: terrain' });
      } else if (level === 2) {
        g.alert({ text: 'Terrain, pull up', level: 'warning', pri: 94, key: 'g:terrain', score: 'terr2', pts, pre: 'caution', urgent: true, repeat, now, detail: 'Terrain, pull up' });
      } else {
        g.alert({ text: 'Terrain, terrain', level: 'caution', pri: 88, key: 'g:terrain', score: 'terr1', pts, pre: repeat ? null : 'caution', repeat, now, detail: 'Terrain, terrain' });
      }
    }
  }

  class Gpws {
    constructor(d) {
      Object.assign(this, { audio: d.audio, settings: d.settings, bus: d.bus, scoring: d.scoring });
      this.terrain = new TerrainAwareness(this);
      this.reset();
    }

    reset() {
      this.timers = {}; this.lastSay = {}; this.aglHist = []; this.liftoffT = null; this.maxAgl = 0;
      this.terrain.reset();
    }
    onLiftoff(now) { this.liftoffT = now; this.maxAgl = 0; }

    held(key, cond, now, ms) {
      if (!cond) { this.timers[key] = null; return false; }
      if (this.timers[key] == null) this.timers[key] = now;
      return now - this.timers[key] >= ms;
    }
    cool(key, now, ms) {
      const last = this.lastSay[key];
      if (last != null && now - last < ms) return false;
      this.lastSay[key] = now;
      return true;
    }

    /** o: { text, level, detail, pri, key, score, pts, now, pre, urgent, repeat } */
    alert(o) {
      this.audio.say(o.text, { voice: 'gpws', priority: o.pri, key: o.key, ttl: o.ttl || 1500, pre: o.pre });
      if (!o.repeat) {
        this.bus.emit('alert', { src: 'GPWS', level: o.level, text: o.detail || o.text, t: o.now });
        if (o.pts > 0) this.scoring.penalty(o.score, o.pts, 'GPWS: ' + (o.detail || o.text), o.now, 20000);
      }
    }

    tick(s, phase, now) {
      if (!this.settings.get('gpws')) { this.terrain.drop(); return; }
      const agl = s.aglFt;
      if (s.onGround || agl == null) { this.timers = {}; this.aglHist = []; this.terrain.drop(); return; }

      this.aglHist.push({ t: now, agl });
      while (this.aglHist.length > 40 || (this.aglHist.length > 2 && now - this.aglHist[0].t > 4000)) this.aglHist.shift();
      this.maxAgl = Math.max(this.maxAgl, agl);

      const sink = -s.vsFpm;
      const flying = s.gsKt > 50;

      // Mode 1: excessive descent rate
      const m1 = flying && agl >= 30 && agl <= 2450;
      const caution = sinkCautionLimit(agl);
      const m1w = this.held('m1w', m1 && sink > caution * 1.45, now, 400);
      const m1c = this.held('m1c', m1 && sink > caution, now, 1000);
      if (m1w) {
        if (this.cool('pullup', now, 1700)) {
          this.alert({ text: 'Pull up', level: 'warning', detail: 'Pull up: excessive sink rate', pri: 100, key: 'g:pullup', score: 'sinkW', pts: 6, pre: 'whoop', urgent: true, now });
        }
      } else if (m1c) {
        if (this.cool('sink', now, 3500)) {
          this.alert({ text: 'Sink rate', level: 'caution', detail: 'Sink rate', pri: 82, key: 'g:sink', score: 'sinkC', pts: 2, now });
        }
      }

      // Mode 2: terrain closure and predictive terrain awareness (state machine, see TerrainAwareness)
      this.terrain.tick(s, phase, now);

      // Mode 3: altitude loss after takeoff
      const m3 = phase === PHASE.CLIMB && this.liftoffT != null && now - this.liftoffT < 90000 &&
        agl > 30 && agl < 700 && this.maxAgl - agl > Math.max(25, this.maxAgl * 0.1) && s.vsFpm < -100;
      if (this.held('m3', m3, now, 800) && this.cool('dontsink', now, 3500)) {
        this.alert({ text: "Don't sink", level: 'caution', detail: "Don't sink", pri: 84, key: 'g:dontsink', score: 'dontsink', pts: 3, now });
      }

      // Mode 4: configuration (only when the gear state has been learned)
      const landingPhase = phase === PHASE.DESCENT || phase === PHASE.APPROACH || phase === PHASE.LANDING;
      const m4g = landingPhase && agl > 30 && agl < 500 && s.gearDown === false && s.vsFpm < -100;
      if (this.held('m4g', m4g, now, 1000) && this.cool('tlg', now, 5000)) {
        this.alert({ text: 'Too low, gear', level: 'warning', detail: 'Too low, gear', pri: 92, key: 'g:gear', score: 'gear', pts: 6, pre: 'gearhorn', now });
      }
      const m4f = this.settings.get('strictAirliner') && phase === PHASE.APPROACH && agl > 30 && agl < 245 &&
        s.gearDown === true && s.flapsOut === false;
      if (this.held('m4f', m4f, now, 1000) && this.cool('tlf', now, 8000)) {
        this.alert({ text: 'Too low, flaps', level: 'warning', detail: 'Too low, flaps', pri: 86, key: 'g:flaps', score: 'flaps', pts: 3, now });
      }
      // Mode 4A style: fast and low with the gear confirmed up, outside the initial climb-out
      const outsideClimbOut = this.liftoffT == null || now - this.liftoffT > 120000;
      const m4t = flying && outsideClimbOut && agl > 50 && agl < 500 && s.iasKt > 190 && s.gearDown === false &&
        s.vsFpm < 300;
      if (this.held('m4t', m4t, now, 1500) && this.cool('tlt', now, 6000)) {
        this.alert({ text: 'Too low, terrain', level: 'warning', detail: 'Too low, terrain', pri: 90, key: 'g:toolow', score: 'toolow', pts: 4, now });
      }

      // Bank angle
      if (s.bankDeg != null && Math.abs(s.bankDeg) > 45 && agl > 30 && this.cool('bank', now, 5000)) {
        this.alert({ text: 'Bank angle', level: 'caution', detail: 'Bank angle', pri: 84, ttl: 2500, key: 'g:bank', score: 'bank45', pts: 2, now });
      }
    }
  }

  /**
   * Takeoff gear-retraction warning.
   * Armed by a real liftoff (not by a bounce, which the phase machine reports separately), disarmed by
   * touchdown or go-around. Warns only while the gear is CONFIRMED down; unknown or in-transit gear
   * state never triggers and silences the warning. It also needs proof that the gear can retract: the
   * aircraft is a recognised airliner, or its gear has been seen moving (fixed-gear aircraft never warn).
   */
  class TakeoffGearMonitor {
    constructor(d) { Object.assign(this, { audio: d.audio, settings: d.settings, bus: d.bus, scoring: d.scoring, assumeRetractable: d.assumeRetractable || (() => false) }); this.reset(); }

    reset() {
      this.armed = false; this.active = false; this.liftoffT = 0; this.lastSay = -1e9;
      this.count = 0; this.climbSince = null;
    }

    onLiftoff(now) { this.reset(); this.armed = true; this.liftoffT = now; }

    disarm() { this._stop(); this.armed = false; }

    _stop() {
      if (this.active) this.audio.purge('g:gearup');
      this.active = false; this.climbSince = null;
    }

    tick(s, phase, now) {
      if (!this.armed || !this.settings.get('gpws') || !this.settings.get('gearUpWarning')) { this._stop(); return; }
      if (s.onGround) { this._stop(); return; }                    // brief ground contact pauses, touchdown disarms
      if (!(this.assumeRetractable() || s.gearMoved)) { this._stop(); return; }  // fixed gear: nothing to retract
      if (s.gearDown !== true) { this._stop(); return; }           // retracted, in transit or unknown: no warning
      const agl = s.aglFt;
      const climbing = agl != null && agl > 50 && s.vsFpm > 150;
      if (!climbing) { this.climbSince = null; this._stop(); return; }
      if (this.climbSince == null) this.climbSince = now;
      const graceMs = this.settings.get('gearUpGraceSec') * 1000;
      if (now - this.liftoffT < graceMs || now - this.climbSince < 1500) return;
      if (phase !== PHASE.CLIMB && phase !== PHASE.CRUISE) return;

      if (!this.active) {
        this.active = true; this.count = 0;
        this.bus.emit('alert', { src: 'GEAR', level: 'warning', text: 'GEAR UP: gear still extended after takeoff', t: now });
        this.scoring.penalty('gearup', 3, 'Gear not retracted after takeoff', now, 120000);
      }
      const interval = this.count < 3 ? 5000 : 4000;
      if (this.count < 8 && now - this.lastSay >= interval) {
        this.lastSay = now; this.count++;
        this.audio.say('Gear up', { voice: 'gpws', priority: 85, key: 'g:gearup', ttl: 1500, pre: 'gearhorn', urgent: true });
      }
    }
  }

  class ConfigMonitor {
    constructor(d) { Object.assign(this, { audio: d.audio, settings: d.settings, bus: d.bus, scoring: d.scoring }); this.reset(); }
    reset() { this.t = null; this.last = -1e9; this.reasons = []; }

    tick(s, phase, now) {
      if (!this.settings.get('gpws')) { this.reasons = []; return; }
      const active = s.onGround && s.throttle > 0.7 && s.gsKt < 40 &&
        (phase === PHASE.TAXI || phase === PHASE.PARKED || phase === PHASE.TAKEOFF);
      const reasons = [];
      if (active) {
        if (s.parkingBrake === true) reasons.push('parking brake');
        if (s.spoilerOut === true) reasons.push('spoilers');
        if (this.settings.get('strictAirliner') && s.flapsOut === false) reasons.push('flaps');
      }
      if (!reasons.length) { this.t = null; this.reasons = []; return; }
      if (this.t == null) this.t = now;
      if (now - this.t < 400) return;
      this.reasons = reasons;
      if (now - this.last < 15000) return;
      this.last = now;
      const text = 'Configuration, ' + reasons[0];
      this.audio.say(text, { voice: 'gpws', priority: 30, key: 'cfg', ttl: 2000, pre: 'caution' });
      this.bus.emit('alert', { src: 'CONFIG', level: 'caution', text: 'Takeoff configuration: ' + reasons.join(', '), t: now });
      this.scoring.penalty('cfg', 3, 'Takeoff configuration: ' + reasons.join(', '), now, 60000);
    }
  }

  class ApproachMonitor {
    constructor(d) { Object.assign(this, { audio: d.audio, settings: d.settings, bus: d.bus, scoring: d.scoring }); this.reset(); }
    reset() { this.prev = null; this.armed = false; }

    tick(s, phase, now) {
      if (!this.settings.get('approachMonitor') || s.onGround || s.aglFt == null) { this.prev = null; return; }
      const agl = s.aglFt, prev = this.prev;
      this.prev = agl;
      if (!this.armed) { if (agl > 1300) this.armed = true; return; }
      if (prev == null || !(prev > 1000 && agl <= 1000)) return;
      this.armed = false;
      if (phase !== PHASE.APPROACH && phase !== PHASE.DESCENT) return;
      const issues = [];
      if (s.gearDown === false) issues.push('gear not down');
      if (-s.vsFpm > 1000) issues.push(`sink rate ${Math.round(-s.vsFpm)} fpm`);
      if (s.bankDeg != null && Math.abs(s.bankDeg) > 15) issues.push('bank over 15°');
      if (this.settings.get('strictAirliner') && s.flapsOut === false) issues.push('flaps retracted');
      if (!issues.length) {
        this.audio.say('Stabilised', { voice: 'gpws', priority: 45, key: 'stab', ttl: 3000 });
        this.bus.emit('log', { text: '1000 ft: stabilised' });
      } else {
        this.audio.say('Not stabilised', { voice: 'gpws', priority: 75, key: 'stab', ttl: 3000 });
        const msg = 'Not stabilised at 1000 ft: ' + issues.join(', ');
        this.bus.emit('alert', { src: 'APP', level: 'caution', text: msg, t: now });
        this.scoring.penalty('stab', 3, msg, now, 60000);
      }
    }
  }

  /* ==========================================================================
   * 9. TCAS: multiplayer traffic with tau-based advisories
   * ======================================================================== */
  const TCAS_LEVELS = [
    { maxAltFt: 10000, tauTA: 40, tauRA: 25, dmodTA: 0.8, dmodRA: 0.55, zthrTA: 850, zthrRA: 600 },
    { maxAltFt: 20000, tauTA: 45, tauRA: 30, dmodTA: 0.8, dmodRA: 0.8, zthrTA: 850, zthrRA: 600 },
    { maxAltFt: Infinity, tauTA: 48, tauRA: 35, dmodTA: 1.0, dmodRA: 1.1, zthrTA: 850, zthrRA: 700 },
  ];

  class Track {
    constructor() { this.s = []; this.lastSeen = 0; }
    push(t, lat, lon, altM) {
      this.lastSeen = t;
      const last = this.s[this.s.length - 1];
      if (last && last.lat === lat && last.lon === lon && last.altM === altM && t - last.t < 1500) return;
      this.s.push({ t, lat, lon, altM });
      while (this.s.length > 14 || (this.s.length > 2 && t - this.s[0].t > 6000)) this.s.shift();
    }
    /** Velocity (m/s) from the newest sample and one at least 0.8 s older. */
    velocity() {
      const n = this.s.length;
      if (n < 2) return null;
      const newest = this.s[n - 1];
      let base = null;
      for (let i = n - 2; i >= 0; i--) {
        if (newest.t - this.s[i].t >= 800) { base = this.s[i]; break; }
      }
      if (!base) return null;
      const dt = (newest.t - base.t) / 1000;
      const d = enu(base.lat, base.lon, newest.lat, newest.lon);
      return { ve: d.e / dt, vn: d.n / dt, vz: (newest.altM - base.altM) / dt };
    }
  }

  /** Normalise a GeoFS multiplayer user. Returns null if the position is unusable. */
  function readUser(u, fallbackKey) {
    if (!u || typeof u !== 'object') return null;
    let c = u.lastUpdate && u.lastUpdate.co;
    if (!Array.isArray(c) || c.length < 3) c = u.referencePoint && u.referencePoint.lla;
    if (!Array.isArray(c) || c.length < 3) return null;
    const lat = c[0], lon = c[1], altM = c[2];
    if (!isNum(lat) || !isNum(lon) || !isNum(altM)) return null;
    if (Math.abs(lat) > 90 || Math.abs(lon) > 180 || altM < -500 || altM > 30000) return null;
    const id = String(u.id ?? u.acid ?? u.uid ?? fallbackKey);
    return { id, callsign: String(u.callsign || u.cs || 'Traffic'), lat, lon, altM };
  }

  function listMultiplayerUsers() {
    const m = window.multiplayer;
    const src = m && m.visibleUsers;
    if (!src || typeof src !== 'object') return [];
    const entries = src instanceof Map ? Array.from(src.entries())
      : Array.isArray(src) ? src.map((u, i) => [String(i), u]) : Object.keys(src).map((k) => [k, src[k]]);
    const myId = m.myId != null ? String(m.myId) : null;
    const out = [];
    for (const [k, u] of entries) {
      const r = readUser(u, k);
      if (r && r.id !== myId) out.push(r);
    }
    return out;
  }

  class Tcas {
    constructor(d) { Object.assign(this, { audio: d.audio, settings: d.settings, bus: d.bus, scoring: d.scoring }); this.reset(); }

    reset() {
      this.own = new Track();
      this.tracks = new Map();
      this.lastScan = -1e9;
      this.contacts = [];
      this.ra = null;
      this.raLastSeen = 0;
      this.taUntil = 0;
      this.lastTaSay = -1e9;
      this.taActive = false;
    }

    _clear() {
      this.contacts = [];
      if (this.ra) { this.ra = null; }
      this.taActive = false;
    }

    tick(s, now) {
      if (!this.settings.get('tcas')) { this._clear(); return; }
      this.own.push(now, s.lat, s.lon, s.altM);
      if (now - this.lastScan < 500) return;
      this.lastScan = now;
      if (s.onGround && s.gsKt < 50) { this._clear(); return; }
      const ownV = this.own.velocity();
      if (!ownV) return;

      const P = TCAS_LEVELS.find((l) => s.altFt < l.maxAltFt);
      const agl = s.aglFt;
      const inhibitAll = agl != null && agl < 400;
      const inhibitRa = agl != null && agl < 1000;
      const heading = s.headingDeg != null ? s.headingDeg : wrap360(deg(Math.atan2(ownV.ve, ownV.vn)));
      const contacts = [];

      for (const u of listMultiplayerUsers()) {
        let tr = this.tracks.get(u.id);
        if (!tr) this.tracks.set(u.id, (tr = new Track()));
        tr.push(now, u.lat, u.lon, u.altM);

        const rel = enu(s.lat, s.lon, u.lat, u.lon);
        const rng = Math.hypot(rel.e, rel.n);
        const dz = u.altM - s.altM;
        if (rng > 20 * NM_M || Math.abs(dz) > 2000) continue;
        const v = tr.velocity();
        const bearing = wrap360(deg(Math.atan2(rel.e, rel.n)));
        const c = {
          id: u.id, callsign: u.callsign, rangeNm: rng / NM_M, relAltFt: dz * M_TO_FT,
          relBearing: wrap360(bearing - heading), status: 'OTHER', tau: Infinity, dzM: dz, vzInt: 0,
        };
        if (v) {
          const gsInt = Math.hypot(v.ve, v.vn) * MS_TO_KT;
          if (gsInt < 25) continue; // stationary or on the ground
          c.vzInt = v.vz;
          const rvE = v.ve - ownV.ve, rvN = v.vn - ownV.vn, rz = v.vz - ownV.vz;
          const dot = rel.e * rvE + rel.n * rvN;
          const v2 = rvE * rvE + rvN * rvN;
          const rangeRate = rng > 1 ? dot / rng : 0;
          const closing = rangeRate < -0.5;
          const tcpa = v2 > 1e-3 ? -dot / v2 : Infinity;
          const tc = clamp(Number.isFinite(tcpa) ? tcpa : 0, 0, 60);
          const miss = tcpa > 0 && Number.isFinite(tcpa) ? Math.hypot(rel.e + rvE * tcpa, rel.n + rvN * tcpa) : rng;
          const dzCpa = dz + rz * tc;
          const vertGap = Math.min(Math.abs(dz), Math.abs(dzCpa));
          const tauFor = (dmod) => (rng > dmod * NM_M ? (rng * rng - (dmod * NM_M) ** 2) / (rng * -rangeRate) : 0);
          if (closing) {
            const tauTA = tauFor(P.dmodTA), tauRA = tauFor(P.dmodRA);
            c.tau = tauRA;
            const ra = (tauRA <= P.tauRA || rng <= P.dmodRA * NM_M) && vertGap <= P.zthrRA * FT_TO_M && miss <= 1.0 * NM_M;
            const ta = (tauTA <= P.tauTA || rng <= P.dmodTA * NM_M) && vertGap <= P.zthrTA * FT_TO_M && miss <= 1.5 * NM_M;
            if (ra) c.status = 'RA'; else if (ta) c.status = 'TA';
            c.tcpa = tcpa;
          }
          if (c.status === 'OTHER' && c.rangeNm < 6 && Math.abs(c.relAltFt) < 1200) c.status = 'PROX';
          if (inhibitAll && (c.status === 'RA' || c.status === 'TA')) c.status = 'PROX';
          else if (inhibitRa && c.status === 'RA') c.status = 'TA';
        }
        contacts.push(c);
      }

      for (const [id, tr] of this.tracks) if (now - tr.lastSeen > 10000) this.tracks.delete(id);

      const rank = { RA: 0, TA: 1, PROX: 2, OTHER: 3 };
      contacts.sort((a, b) => rank[a.status] - rank[b.status] || a.rangeNm - b.rangeNm);
      this.contacts = contacts.slice(0, 5);

      this._updateRa(contacts.filter((c) => c.status === 'RA').sort((a, b) => a.tau - b.tau), s, ownV, now);
      this._updateTa(contacts.some((c) => c.status === 'TA') && !this.ra, now);
    }

    _chooseSense(c, s, ownV) {
      const t = clamp(Number.isFinite(c.tcpa) ? c.tcpa : 15, 5, 30);
      const resp = (1500 * FT_TO_M) / 60;
      const intruderAlt = s.altM + c.dzM + c.vzInt * t;
      const sep = (vzNew) => Math.abs(intruderAlt - (s.altM + ownV.vz * Math.min(5, t) + vzNew * Math.max(0, t - 5)));
      const sepUp = sep(resp), sepDown = sep(-resp);
      const alim = 700 * FT_TO_M;
      const nonCrossing = c.dzM > 0 ? 'DESCEND' : 'CLIMB';
      const nc = nonCrossing === 'CLIMB' ? sepUp : sepDown;
      if (nc >= alim) return nonCrossing;
      return sepUp >= sepDown ? 'CLIMB' : 'DESCEND';
    }

    _updateRa(raList, s, ownV, now) {
      if (raList.length) {
        this.raLastSeen = now;
        if (!this.ra) {
          const sense = this._chooseSense(raList[0], s, ownV);
          this.ra = { sense, since: now, lastSay: now, complied: false, maintained: false, c: raList[0] };
          this._sayRa(now);
          this.bus.emit('alert', { src: 'TCAS', level: 'warning', text: `TCAS RA: ${sense} (${raList[0].callsign})`, t: now });
          this.scoring.penalty('tcas-ra', 4, 'TCAS resolution advisory', now, 60000);
        }
      }
      const ra = this.ra;
      if (!ra) return;
      const ok = ra.sense === 'CLIMB' ? s.vsFpm >= 1300 : s.vsFpm <= -1300;
      if (ok && !ra.complied && now - ra.since >= 1500) {
        ra.complied = true;
        if (!ra.maintained) {
          ra.maintained = true;
          this.audio.say('Maintain vertical speed, maintain', { voice: 'gpws', priority: 88, key: 'tcas:maint', ttl: 2000 });
        }
      }
      ra.complied = ok && ra.complied;
      if (!ok && now - ra.lastSay >= 5000) { ra.lastSay = now; this._sayRa(now); }
      if (!ok && now - ra.since > 8000) this.scoring.penalty('tcas-noncomply', 4, 'TCAS RA not followed', now, 60000);
      if (!raList.length && now - this.raLastSeen > 2000) {
        this.audio.say('Clear of conflict', { voice: 'gpws', priority: 60, key: 'tcas:clear', ttl: 3000 });
        this.bus.emit('alert', { src: 'TCAS', level: 'info', text: 'TCAS: clear of conflict', t: now });
        this.ra = null;
      }
    }

    _sayRa(now) {
      const text = this.ra.sense === 'CLIMB' ? 'Climb, climb now' : 'Descend, descend now';
      this.audio.say(text, { voice: 'gpws', priority: 90, key: 'tcas:ra', ttl: 2500, pre: 'whoop', urgent: true });
    }

    _updateTa(taPresent, now) {
      if (taPresent) {
        this.taUntil = now + 4000;
        if (!this.taActive && now - this.lastTaSay > 8000) {
          this.lastTaSay = now;
          this.audio.say('Traffic, traffic', { voice: 'gpws', priority: 70, key: 'tcas:ta', ttl: 2000 });
          this.bus.emit('alert', { src: 'TCAS', level: 'caution', text: 'TCAS TA: traffic, traffic', t: now });
          this.scoring.penalty('tcas-ta', 1, 'TCAS traffic advisory', now, 60000);
        }
        this.taActive = true;
      } else if (this.taActive && now > this.taUntil) {
        this.taActive = false;
      }
    }
  }

  /* ==========================================================================
   * 10. Spoilers: arming and auto-deploy on touchdown (the only write to GeoFS)
   * ======================================================================== */
  const SPOILER_STRATEGIES = ['assign', 'setter', 'key'];

  class Spoilers {
    constructor(d) { Object.assign(this, { audio: d.audio, bus: d.bus }); this.armed = false; this.deployedByUs = false; this.pending = null; }

    reset() { this.armed = false; this.deployedByUs = false; this.pending = null; }

    toggleArm() {
      this.armed = !this.armed;
      this.audio.chime('click', { priority: 10, ttl: 500 });
      this.bus.emit('log', { text: this.armed ? 'Spoilers ARMED' : 'Spoilers disarmed' });
      return this.armed;
    }

    _target() {
      const v = window.geofs && geofs.animation && geofs.animation.values;
      const t = pickNum(v, ['airbrakesTarget']);
      if (t != null) return t > 0.5;
      const c = window.controls && controls.airbrakes;
      if (c && isNum(c.target)) return c.target > 0.5;
      const p = pickNum(v, ['airbrakesPosition']);
      return p != null ? p > 0.5 : null;
    }

    deployed() {
      const v = window.geofs && geofs.animation && geofs.animation.values;
      const p = pickNum(v, ['airbrakesPosition']);
      return p != null ? p > 0.5 : this._target();
    }

    available() {
      const v = window.geofs && geofs.animation && geofs.animation.values;
      return pickNum(v, ['airbrakesPosition', 'airbrakesTarget']) != null;
    }

    _attempt(want, idx) {
      const c = window.controls;
      switch (SPOILER_STRATEGIES[idx]) {
        case 'assign':
          if (c && c.airbrakes && isNum(c.airbrakes.target)) { c.airbrakes.target = want ? 1 : 0; return true; }
          return false;
        case 'setter': {
          const st = c && c.setters && c.setters.setAirbrakes;
          if (st && typeof st.set === 'function') { st.set(); return true; }
          return false;
        }
        case 'key':
          try {
            const mk = (type) => new KeyboardEvent(type, { key: 'b', code: 'KeyB', keyCode: 66, which: 66, bubbles: true, cancelable: true });
            document.dispatchEvent(mk('keydown'));
            document.dispatchEvent(mk('keyup'));
            return true;
          } catch (_) { return false; }
        default: return false;
      }
    }

    command(want, now) {
      const current = this._target();
      if (current === want) return;
      let idx = 0;
      while (idx < SPOILER_STRATEGIES.length && !this._attempt(want, idx)) idx++;
      this.pending = idx < SPOILER_STRATEGIES.length ? { want, idx, t: now } : null;
      // Without readable state we cannot verify, so do not escalate beyond the first strategy.
      if (current === null) this.pending = null;
    }

    onTouchdown(ev, now) {
      if (!this.armed) return;
      if (ev.bounce || ev.airTimeS < 8) return;
      this.armed = false;
      this.deployedByUs = true;
      this.command(true, now);
      this.bus.emit('log', { text: 'Spoilers deployed (auto)' });
    }

    tick(s, phase, now) {
      const p = this.pending;
      if (p) {
        const st = this._target();
        if (st === p.want) this.pending = null;
        else if (now - p.t >= 900) {
          let idx = p.idx + 1;
          while (idx < SPOILER_STRATEGIES.length && !this._attempt(p.want, idx)) idx++;
          if (idx >= SPOILER_STRATEGIES.length) {
            this.pending = null;
            this.bus.emit('log', { text: 'Could not actuate spoilers: use the B key' });
          } else this.pending = { want: p.want, idx, t: now };
        }
      }
      if (this.deployedByUs && phase === PHASE.TAXI && s.onGround) {
        this.deployedByUs = false;
        this.command(false, now);
        this.bus.emit('log', { text: 'Spoilers retracted' });
      }
    }
  }

  /* ==========================================================================
   * 11. Dispatch: reads the flight plan that is already loaded in GeoFS. Nothing is generated.
   * ======================================================================== */
  /**
   * GeoFS does not document its flight-plan object. The reader looks for geofs.flightPlan and an
   * array of waypoints under a few plausible property names, and accepts waypoints shaped as
   * {lat, lon, alt?, ident?} or [lat, lon, alt?]. These names are UNVERIFIED against a live GeoFS
   * build; GeoFSCivSuite.probeFlightPlan() prints what is actually there. If nothing readable is
   * found the panel says "NO FLIGHT PLAN LOADED" and no data is invented.
   */
  const PLAN_ARRAY_KEYS = ['waypointArray', 'waypoints', 'route', 'points'];

  function readWaypoint(w) {
    if (!w) return null;
    let lat = null, lon = null, alt = null, name = '';
    if (Array.isArray(w)) {
      lat = w[0]; lon = w[1]; alt = isNum(w[2]) ? w[2] : null;
    } else if (typeof w === 'object') {
      lat = pickNum(w, ['lat', 'latitude']);
      lon = pickNum(w, ['lon', 'lng', 'long', 'longitude']);
      if (lat == null || lon == null) {
        const arr = w.lla || w.coords || w.location || w.position;
        if (Array.isArray(arr)) { lat = arr[0]; lon = arr[1]; alt = isNum(arr[2]) ? arr[2] : null; }
      } else alt = pickNum(w, ['alt', 'altitude', 'elevation']);
      const raw = w.ident || w.name || w.icao || w.id || w.label;
      if (typeof raw === 'string' || typeof raw === 'number') name = String(raw).slice(0, 12);
    } else return null;
    if (!isNum(lat) || !isNum(lon) || Math.abs(lat) > 90 || Math.abs(lon) > 180) return null;
    return { lat, lon, alt, name };
  }

  class Dispatch {
    constructor(bus) {
      this.bus = bus;
      this.plan = null;
      this.sig = '';
      this.source = null;
    }

    _locate() {
      const g = window.geofs;
      const fp = g && g.flightPlan;
      if (!fp || typeof fp !== 'object') return null;
      for (const k of PLAN_ARRAY_KEYS) {
        if (Array.isArray(fp[k])) return { arr: fp[k], key: k };
      }
      return null;
    }

    /** Re-read the GeoFS plan; emits 'flightplan' when it changes. Never writes to GeoFS. */
    poll() {
      let found = null;
      try { found = this._locate(); } catch (_) { found = null; }
      const wpts = [];
      if (found) {
        for (const w of found.arr) {
          const r = readWaypoint(w);
          if (r) wpts.push(r);
        }
      }
      const sig = wpts.map((w) => `${w.lat.toFixed(4)},${w.lon.toFixed(4)},${w.name}`).join('|');
      if (sig === this.sig) return;
      this.sig = sig;
      if (!wpts.length) {
        this.plan = null; this.source = null;
        this.bus.emit('flightplan', null);
        return;
      }
      const legM = [];
      for (let i = 0; i < wpts.length - 1; i++) legM.push(haversineM(wpts[i].lat, wpts[i].lon, wpts[i + 1].lat, wpts[i + 1].lon));
      const tailM = new Array(wpts.length).fill(0); // tailM[i] = length of all legs from waypoint i to the end
      for (let i = wpts.length - 2; i >= 0; i--) tailM[i] = tailM[i + 1] + legM[i];
      this.source = found.key;
      this.plan = { wpts, legM, tailM, totalNm: tailM[0] / NM_M };
      this.bus.emit('flightplan', this.plan);
    }

    label(w) { return w.name || `${w.lat.toFixed(2)},${w.lon.toFixed(2)}`; }

    /** Along-route progress: nearest leg, remaining distance and next waypoint. */
    progress(s) {
      const p = this.plan;
      if (!p || !s) return null;
      const w = p.wpts;
      if (w.length === 1) {
        return { remNm: haversineM(s.lat, s.lon, w[0].lat, w[0].lon) / NM_M, next: w[0] };
      }
      let best = null;
      for (let i = 0; i < w.length - 1; i++) {
        const L = p.legM[i];
        const da = haversineM(w[i].lat, w[i].lon, s.lat, s.lon);
        const db = haversineM(s.lat, s.lon, w[i + 1].lat, w[i + 1].lon);
        const excess = da + db - L;
        if (!best || excess < best.excess) {
          const t = L > 1 ? clamp((da * da - db * db + L * L) / (2 * L * L), 0, 1) : 1;
          best = { i, t, excess };
        }
      }
      const remM = (1 - best.t) * p.legM[best.i] + p.tailM[best.i + 1];
      let nextIdx = best.i + 1;
      if (best.t > 0.999 && nextIdx < w.length - 1) nextIdx++;
      return { remNm: remM / NM_M, next: w[nextIdx] };
    }

    remainingNm(s) { const pr = this.progress(s); return pr ? pr.remNm : null; }

    eteMin(s) {
      const d = this.remainingNm(s);
      return d != null && s && s.gsKt > 120 ? (d / s.gsKt) * 60 : null;
    }

    destName() { return this.plan ? this.label(this.plan.wpts[this.plan.wpts.length - 1]) : null; }
  }

  /* ==========================================================================
   * 12. Cabin PA and seat-belt sign (disabled by default, kept as an option)
   * ======================================================================== */
  class CabinPA {
    constructor(d) { Object.assign(this, { audio: d.audio, settings: d.settings, bus: d.bus, dispatch: d.dispatch }); this.resetLeg(); }

    resetLeg() { this.fired = new Set(); this.prevAlt = null; this.seatbelt = true; this.cruiseSeen = false; }

    _dest() { return this.dispatch.destName() || 'our destination'; }

    /** Nothing reaches the audio queue while the setting is off. */
    _announce(id, text, chime, o = {}) {
      if (this.fired.has(id)) return;
      this.fired.add(id);
      if (!this.settings.get('pa')) return;
      if (chime) this.audio.chime(chime, { priority: 20 });
      this.audio.say(text, { voice: 'pa', priority: 20, key: 'pa:' + id, ttl: 20000, resumable: true });
      this.bus.emit('log', { text: 'Cabin: ' + (o.short || id) });
    }

    onPhase(ev, s) {
      const { from, to } = ev;
      if (to === PHASE.TAXI && from === PHASE.PARKED) {
        this.seatbelt = true;
        this._announce('taxi', `Ladies and gentlemen, welcome aboard. We are now taxiing to the runway. Please make sure your seat belt is fastened, your seat back is upright and your tray table is stowed.`, 'pa', { short: 'welcome aboard' });
      } else if (to === PHASE.TAKEOFF) {
        this._announce('takeoff', 'Cabin crew, take your seats for takeoff.', 'pa', { short: 'seats for takeoff' });
      } else if (to === PHASE.CRUISE && !this.cruiseSeen && from !== null) {
        this.cruiseSeen = true;
        const ete = fmtDurationSpoken(this.dispatch.eteMin(s));
        const level = s.altFt >= 18000 ? flightLevelWords(Math.round(s.altFt / 100)) : `${Math.round(s.altFt / 100) * 100} feet`;
        this._announce('cruise', `Ladies and gentlemen, we have reached our cruising altitude of ${level}. ${ete ? `Our flight time remaining is approximately ${ete}. ` : ''}Please relax and enjoy the flight.`, 'pa', { short: 'cruise altitude' });
      } else if ((to === PHASE.DESCENT || to === PHASE.APPROACH) && from !== null && from !== PHASE.PARKED && from !== PHASE.TAXI) {
        this._announce('descent', `Ladies and gentlemen, we have started our descent into ${this._dest()}. Please return to your seats and make sure your tray table is stowed.`, 'pa', { short: 'descent' });
      }
      if (to === PHASE.APPROACH) this._announce('approach', 'Cabin crew, seats for landing.', 'pa', { short: 'seats for landing' });
      if (to === PHASE.TAXI && from === PHASE.ROLLOUT) {
        this._announce('landed', `Ladies and gentlemen, welcome to ${this._dest()}. For your safety, please remain seated with your seat belt fastened until the aircraft has come to a complete stop at the gate.`, null, { short: 'welcome to destination' });
      }
    }

    arrival() { this._announce('arrival', 'Cabin crew, doors to arrival and cross-check.', 'pa', { short: 'doors to arrival' }); }

    tick(s) {
      if (s.onGround) { this.prevAlt = null; return; }
      const alt = s.altFt, prev = this.prevAlt;
      this.prevAlt = alt;
      if (prev == null) return;
      if (prev < 10000 && alt >= 10000) {
        this.seatbelt = false;
        this._announce('climb10k', 'Ladies and gentlemen, the captain has switched off the seat belt sign. You may now move about the cabin, but we recommend keeping your seat belt fastened while seated.', 'seatbelt', { short: 'seat belt sign off' });
      } else if (prev >= 10000 && alt < 10000) {
        this.seatbelt = true;
        this._announce('desc10k', 'Ladies and gentlemen, the seat belt sign has been switched on. Cabin crew, prepare the cabin for landing.', 'seatbelt', { short: 'seat belt sign on' });
      }
    }
  }

  /* ==========================================================================
   * 13. Landing debrief
   * ======================================================================== */
  function rateLanding(fpm) {
    const a = Math.abs(fpm);
    if (a <= 150) return { grade: 'Smooth', flight: 0, comfort: 0 };
    if (a <= 300) return { grade: 'Good', flight: 0, comfort: 2 };
    if (a <= 500) return { grade: 'Firm', flight: 4, comfort: 8 };
    if (a <= 700) return { grade: 'Hard', flight: 12, comfort: 25 };
    if (a <= 900) return { grade: 'Very hard', flight: 22, comfort: 45 };
    return { grade: 'Severe', flight: 35, comfort: 70 };
  }

  class Debrief {
    constructor(d) { Object.assign(this, { bus: d.bus, scoring: d.scoring, dispatch: d.dispatch }); this.reset(); }
    reset() { this.pending = null; this.last = null; }

    onTouchdown(ev, s) {
      if (this.pending) {
        this.pending.bounce = true;
        this.pending.vs = Math.min(this.pending.vs, ev.vsFpm);
        return;
      }
      this.pending = { t: ev.t, vs: ev.vsFpm, gs: ev.gsKt, bounce: ev.bounce, peakNz: s.nzFast };
    }

    tick(s, now) {
      const p = this.pending;
      if (!p) return;
      p.peakNz = Math.max(p.peakNz, s.nzFast);
      if (now - p.t < 2000) return;
      this.pending = null;
      const r = rateLanding(p.vs);
      let flightPts = r.flight + (p.bounce ? 3 : 0);
      const peakG = Math.round(p.peakNz * 10) / 10;
      if (peakG > 2.0) flightPts += 5;
      this.scoring.penalty('landing', flightPts, `Landing ${Math.round(p.vs)} fpm (${r.grade})`, now, 0);
      this.scoring.comfortHit(r.comfort + (p.bounce ? 5 : 0), r.comfort > 0 ? 'Hard landing' : '');
      const distNm = this.dispatch.remainingNm(s);
      const report = { vsFpm: Math.round(p.vs), peakG, grade: r.grade, bounce: p.bounce, gsKt: Math.round(p.gs), distToDestNm: distNm == null ? null : Math.round(distNm * 10) / 10 };
      this.last = report;
      this.bus.emit('landing', report);
    }
  }

  /* ==========================================================================
   * 14. HUD (Shadow DOM): compact avionics-style panel plus a minimal warning strip
   * ======================================================================== */
  const HUD_CSS = `
    :host { all: initial; }
    * { box-sizing: border-box; }
    [hidden] { display: none !important; }
    .panel { position: fixed; left: 8px; top: 56px; z-index: 99990; width: min(244px, calc(100vw - 16px));
      max-height: calc(100vh - 110px); display: flex; flex-direction: column; color: #cfd8e3;
      font: 11px/1.3 ui-monospace, "SF Mono", Consolas, "Liberation Mono", monospace;
      background: rgba(8, 12, 18, 0.9); border: 1px solid #2a3646; border-radius: 3px;
      box-shadow: 0 2px 10px rgba(0,0,0,0.5); }
    .bar { display: flex; align-items: center; gap: 4px; padding: 3px 4px 3px 6px; cursor: grab; touch-action: none;
      border-bottom: 1px solid #243040; user-select: none; }
    .bar:active { cursor: grabbing; }
    .ttl { flex: 1; font-weight: 700; letter-spacing: .12em; font-size: 10px; color: #8fa3bb; }
    .ph { font-weight: 700; font-size: 10px; padding: 1px 5px; border: 1px solid #3a4b62; color: #e6edf6; }
    button { font: inherit; color: inherit; background: #131c28; border: 1px solid #2f3e52; border-radius: 2px; padding: 1px 6px; cursor: pointer; }
    button:hover { background: #1b2736; }
    button:focus-visible, input:focus-visible, summary:focus-visible { outline: 1px solid #6fb1ff; outline-offset: 1px; }
    button.ic { padding: 0 5px; line-height: 16px; }
    .body { overflow-y: auto; display: grid; gap: 0; }
    .banner { padding: 4px 6px; font-weight: 700; letter-spacing: .04em; color: #fff; background: #5c4300; }
    .banner.warning { background: #8a1818; }
    .banner.info { background: #1d4a73; }
    .pfd { display: grid; grid-template-columns: repeat(3, 1fr); gap: 1px; background: #1a2430; }
    .pfd > div { background: #0b1118; padding: 3px 6px 2px; }
    .lbl { display: block; font-size: 9px; color: #6f8199; letter-spacing: .08em; }
    .big { font-size: 15px; font-weight: 700; font-variant-numeric: tabular-nums; color: #f1f5fa; }
    .cfg { display: grid; grid-template-columns: repeat(3, 1fr); gap: 1px; background: #1a2430; border-top: 1px solid #1a2430; }
    .cfg > div { background: #0b1118; padding: 2px 6px; }
    .v { font-weight: 700; font-variant-numeric: tabular-nums; }
    .g { color: #3ddc84; } .a { color: #ffb020; } .r { color: #ff5252; } .dim { color: #6f8199; }
    .sec { padding: 4px 6px; border-top: 1px solid #1a2430; display: grid; gap: 1px; }
    .rt { font-weight: 700; font-size: 12px; color: #f1f5fa; }
    .tfc { list-style: none; margin: 0; padding: 0; display: grid; gap: 1px; font-variant-numeric: tabular-nums; }
    .tfc li { display: flex; justify-content: space-between; gap: 6px; }
    .st-RA { color: #ff5252; font-weight: 700; } .st-TA { color: #ffb020; font-weight: 700; }
    .st-PROX { color: #8fc4ff; } .st-OTHER { color: #6f8199; }
    details { border-top: 1px solid #1a2430; }
    summary { cursor: pointer; padding: 3px 6px; color: #8fa3bb; font-size: 10px; letter-spacing: .1em; }
    .more { padding: 2px 6px 6px; display: grid; gap: 4px; }
    .more label { display: flex; align-items: center; justify-content: space-between; gap: 8px; }
    .row { display: flex; gap: 4px; flex-wrap: wrap; }
    input[type="number"] { width: 62px; background: #0b1118; color: inherit; border: 1px solid #2f3e52; border-radius: 2px; padding: 1px 3px; font: inherit; }
    input[type="range"] { width: 100px; }
    .log { margin: 0; padding: 0; list-style: none; max-height: 78px; overflow-y: auto; color: #8fa3bb; font-size: 10px; }
    .hint { color: #ffb020; font-size: 10px; }
    .strip { position: fixed; top: 44px; left: 50%; transform: translateX(-50%); z-index: 99991; pointer-events: none;
      padding: 3px 12px; border-radius: 2px; font: 700 12px/1.3 ui-monospace, Consolas, monospace; letter-spacing: .08em;
      color: #fff; background: #5c4300; border: 1px solid rgba(255,255,255,.25); max-width: calc(100vw - 16px); white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
    .strip.warning { background: #8a1818; } .strip.info { background: #1d4a73; }
    @media (max-width: 600px) { .panel { top: 48px; font-size: 10px; } }
  `;

  function el(tag, props, children) {
    const n = document.createElement(tag);
    if (props) {
      for (const k of Object.keys(props)) {
        const v = props[k];
        if (k === 'class') n.className = v;
        else if (k === 'text') n.textContent = v;
        else if (k.startsWith('on') && typeof v === 'function') n.addEventListener(k.slice(2), v);
        else if (v === true) n.setAttribute(k, '');
        else if (v !== false && v != null) n.setAttribute(k, String(v));
      }
    }
    if (children) for (const c of children) if (c) n.appendChild(typeof c === 'string' ? document.createTextNode(c) : c);
    return n;
  }
  const setText = (node, text) => { if (node.textContent !== text) node.textContent = text; };
  const setCls = (node, cls) => { if (node.className !== cls) node.className = cls; };
  const setHidden = (node, hidden) => { if (node.hidden !== hidden) node.hidden = hidden; };

  class Hud {
    constructor(suite) {
      this.suite = suite;
      this.logLines = [];
      this.toastMsg = null;
      this.r = {};
      this._build();
      this._wire();
      this.applyVisibility();
    }

    _build() {
      const r = this.r;
      const settings = this.suite.settings;
      this.host = el('div', { id: 'geofs-civ-suite-host' });
      this.root = this.host.attachShadow({ mode: 'open' });
      const style = el('style');
      style.textContent = HUD_CSS;

      r.phase = el('span', { class: 'ph', text: '--' });
      r.btnCollapse = el('button', { class: 'ic', 'aria-label': 'Collapse or expand panel', 'aria-expanded': 'true', text: '▾' });
      r.btnHide = el('button', { class: 'ic', 'aria-label': 'Hide HUD (Alt+Shift+H)', text: '✕' });
      r.bar = el('div', { class: 'bar' }, [el('span', { class: 'ttl', text: 'CIVIL SUITE' }), r.phase, r.btnCollapse, r.btnHide]);

      r.banner = el('div', { class: 'banner', role: 'alert', hidden: true });
      r.waiting = el('div', { class: 'sec dim', text: 'Waiting for GeoFS telemetry...' });
      r.unsup = el('div', { class: 'sec dim', text: '', hidden: true });

      const cell = (label) => { const b = el('span', { class: 'big', text: '--' }); return { b, node: el('div', {}, [el('span', { class: 'lbl', text: label }), b]) }; };
      const cAgl = cell('RA FT'), cIas = cell('IAS KT'), cVs = cell('V/S FPM');
      r.agl = cAgl.b; r.ias = cIas.b; r.vs = cVs.b;
      const pfd = el('div', { class: 'pfd' }, [cAgl.node, cIas.node, cVs.node]);

      const chip = (label) => { const v = el('span', { class: 'v dim', text: '--' }); return { v, node: el('div', {}, [el('span', { class: 'lbl', text: label }), v]) }; };
      const cGear = chip('GEAR'), cFlaps = chip('FLAPS'), cBrake = chip('PARK BRK'), cAp = chip('A/P'), cTerr = chip('TERRAIN'), cCfg = chip('CONFIG');
      r.gear = cGear.v; r.flaps = cFlaps.v; r.brake = cBrake.v; r.ap = cAp.v; r.terr = cTerr.v; r.cfgw = cCfg.v;
      r.chipTerr = cTerr.node; r.chipCfg = cCfg.node;
      const cfg = el('div', { class: 'cfg' }, [cGear.node, cFlaps.node, cBrake.node, cAp.node, cTerr.node, cCfg.node]);

      r.route = el('div', { class: 'rt', text: 'NO FLIGHT PLAN LOADED' });
      r.meta = el('div', { class: 'dim', text: '' });
      r.dist = el('div', { text: '' });
      const planSec = el('div', { class: 'sec', 'aria-label': 'Flight plan' }, [el('span', { class: 'lbl', text: 'FLIGHT PLAN' }), r.route, r.meta, r.dist]);

      r.traffic = el('ul', { class: 'tfc', 'aria-label': 'Traffic' });
      r.tfcSec = el('div', { class: 'sec', 'aria-label': 'TCAS traffic' }, [el('span', { class: 'lbl', text: 'TCAS' }), r.traffic]);

      // Secondary information (collapsed by default)
      r.score = el('div', { text: '' });
      r.comfortNote = el('div', { class: 'dim', text: '' });
      r.landing = el('div', { text: 'No landing yet' });
      r.btnSpoil = el('button', { 'aria-pressed': 'false', text: 'Spoilers: DISARMED' });
      r.btnCopy = el('button', { text: 'Copy PIREP' });
      r.btnTest = el('button', { text: 'Test audio' });
      r.vspd = el('div', { class: 'dim', text: '' });

      const chk = (key, label) => {
        const input = el('input', { type: 'checkbox' });
        input.checked = !!settings.get(key);
        input.addEventListener('change', () => settings.set(key, input.checked));
        r['chk_' + key] = input;
        return el('label', {}, [el('span', { text: label }), input]);
      };
      const num = (key, label, min, max, step) => {
        const input = el('input', { type: 'number', min: String(min), max: String(max), step: String(step), 'aria-label': label });
        input.value = String(settings.get(key));
        input.addEventListener('change', () => {
          const v = parseInt(input.value, 10);
          if (Number.isFinite(v)) settings.set(key, v);
          input.value = String(settings.get(key));
        });
        return el('label', {}, [el('span', { text: label }), input]);
      };
      r.volume = el('input', { type: 'range', min: '0', max: '1', step: '0.05', 'aria-label': 'Volume' });
      r.volume.value = String(settings.get('volume'));
      r.volume.addEventListener('input', () => settings.set('volume', parseFloat(r.volume.value)));
      r.v1 = el('input', { type: 'number', min: '0', max: '400', step: '1', 'aria-label': 'V1 knots' });
      r.vr = el('input', { type: 'number', min: '0', max: '400', step: '1', 'aria-label': 'VR knots' });
      const applyV = () => this.suite.setVSpeeds(parseInt(r.v1.value, 10), parseInt(r.vr.value, 10));
      r.v1.addEventListener('change', applyV); r.vr.addEventListener('change', applyV);
      r.caps = el('div', { class: 'dim', text: '' });
      r.audioHint = el('div', { class: 'hint', text: '', role: 'status' });
      r.log = el('ul', { class: 'log', 'aria-live': 'polite', 'aria-label': 'Event log' });

      // Per-aircraft alerts switch (always visible so an unrecognised airliner can be enabled)
      r.chkAircraft = el('input', { type: 'checkbox', 'aria-label': 'Alerts for this aircraft' });
      r.chkAircraft.addEventListener('change', () => this.suite.setAircraftEnabled(r.chkAircraft.checked));
      r.profLbl = el('span', { text: 'Alerts for this aircraft' });
      const profRow = el('label', {}, [r.profLbl, r.chkAircraft]);

      r.settingsBox = el('details', {}, [
        el('summary', { text: 'SETTINGS' }),
        el('div', { class: 'more' }, [
          chk('voice', 'Voice and sounds'),
          el('label', {}, [el('span', { text: 'Volume' }), r.volume]),
          chk('speechFallback', 'Browser speech if a clip is missing'),
          chk('callouts', 'Callouts'),
          chk('gpws', 'GPWS and config warnings'),
          chk('terrainAhead', 'Forward terrain probe'),
          chk('gearUpWarning', 'Takeoff gear-up warning'),
          num('gearUpGraceSec', 'Gear-up grace (s)', 2, 30, 1),
          chk('tcas', 'TCAS'),
          chk('pa', 'Cabin PA (experimental)'),
          chk('approachMonitor', 'Stabilised approach check'),
          chk('strictAirliner', 'Airliner rules (flaps, retard)'),
          num('decisionHeight', 'Decision height (ft, 0 = off)', 0, 1000, 10),
          el('label', {}, [el('span', { text: 'V1 (kt)' }), r.v1]),
          el('label', {}, [el('span', { text: 'VR (kt)' }), r.vr]),
        ]),
      ]);
      r.btnRow = el('div', { class: 'row' }, [r.btnSpoil, r.btnCopy, r.btnTest]);
      r.moreAlertOnly = [r.score, r.comfortNote, r.vspd, r.landing, r.btnRow, r.audioHint, r.log];
      const moreBox = el('details', {}, [
        el('summary', { text: 'MORE' }),
        el('div', { class: 'more' }, [profRow, r.score, r.comfortNote, r.vspd, r.landing, r.btnRow, r.caps, r.audioHint, r.log]),
      ]);

      r.body = el('div', { class: 'body' }, [r.banner, r.waiting, r.unsup, pfd, cfg, planSec, r.tfcSec, moreBox, r.settingsBox]);
      r.panel = el('div', { class: 'panel', role: 'region', 'aria-label': 'GeoFS Civil Aviation Realism Suite' }, [r.bar, r.body]);
      r.strip = el('div', { class: 'strip', role: 'alert', hidden: true });
      this.root.append(style, r.panel, r.strip);
    }

    _wire() {
      const r = this.r, s = this.suite;
      // Keep keystrokes in our inputs away from the GeoFS controls, and mouse input away from the globe.
      for (const t of ['keydown', 'keyup', 'keypress']) {
        r.panel.addEventListener(t, (e) => { if (e.target && /^(INPUT|SELECT|TEXTAREA)$/.test(e.target.tagName)) e.stopPropagation(); });
      }
      for (const t of ['mousedown', 'mouseup', 'click', 'dblclick', 'wheel', 'contextmenu', 'touchstart']) {
        r.panel.addEventListener(t, (e) => e.stopPropagation(), { passive: true });
      }
      r.btnCollapse.addEventListener('click', () => { s.settings.set('hudCollapsed', !s.settings.get('hudCollapsed')); this.applyVisibility(); });
      r.btnHide.addEventListener('click', () => s.setHudVisible(false));
      r.btnSpoil.addEventListener('click', () => s.spoilers.toggleArm());
      r.btnTest.addEventListener('click', () => {
        s.audio.unlock();
        s.audio.say('Terrain, terrain', { voice: 'gpws', priority: 88, key: 'test', ttl: 3000, pre: 'caution' });
      });
      r.btnCopy.addEventListener('click', () => s.copyPirep());
      this._wireDrag();
      this._onResize = () => this._clampPosition();
      window.addEventListener('resize', this._onResize);
    }

    _wireDrag() {
      const { bar, panel } = this.r;
      let drag = null;
      bar.addEventListener('pointerdown', (e) => {
        if (e.target.closest('button')) return;
        const rect = panel.getBoundingClientRect();
        drag = { dx: e.clientX - rect.left, dy: e.clientY - rect.top };
        try { bar.setPointerCapture(e.pointerId); } catch (_) { /* ignore */ }
      });
      bar.addEventListener('pointermove', (e) => {
        if (!drag) return;
        this._moveTo(e.clientX - drag.dx, e.clientY - drag.dy);
      });
      const end = () => {
        if (!drag) return;
        drag = null;
        const rect = panel.getBoundingClientRect();
        this.suite.settings.set('hudX', Math.round(rect.left));
        this.suite.settings.set('hudY', Math.round(rect.top));
      };
      bar.addEventListener('pointerup', end);
      bar.addEventListener('pointercancel', end);
    }

    _moveTo(x, y) {
      const { panel } = this.r;
      const w = panel.offsetWidth || 244;
      panel.style.left = clamp(x, 0, Math.max(0, window.innerWidth - Math.min(w, 80))) + 'px';
      panel.style.top = clamp(y, 0, Math.max(0, window.innerHeight - 40)) + 'px';
    }

    _clampPosition() {
      const s = this.suite.settings;
      if (s.get('hudX') >= 0 && s.get('hudY') >= 0) this._moveTo(s.get('hudX'), s.get('hudY'));
    }

    applyVisibility() {
      const s = this.suite.settings, r = this.r;
      const collapsed = s.get('hudCollapsed');
      r.panel.hidden = !this.suite.hudWanted();
      r.body.hidden = collapsed;
      r.btnCollapse.setAttribute('aria-expanded', String(!collapsed));
      r.btnCollapse.textContent = collapsed ? '▸' : '▾';
      this._clampPosition();
    }

    mount() { if (document.body && !this.host.isConnected) document.body.appendChild(this.host); }
    unmount() { window.removeEventListener('resize', this._onResize); if (this.host.parentNode) this.host.parentNode.removeChild(this.host); }

    pushLog(text) {
      const t = new Date();
      const hh = String(t.getHours()).padStart(2, '0'), mm = String(t.getMinutes()).padStart(2, '0'), ss = String(t.getSeconds()).padStart(2, '0');
      this.logLines.push(`${hh}:${mm}:${ss} ${text}`);
      if (this.logLines.length > 40) this.logLines.shift();
      this.logDirty = true;
    }

    /** Short info message in the warning strip (used when the HUD is hidden). */
    toast(text, ms) { this.toastMsg = { text, until: performance.now() + ms }; }

    render(m) {
      const r = this.r;
      const top = m.warnings.length ? m.warnings[0] : null;

      // Warning strip: independent of the panel, shown whenever the panel is hidden or collapsed.
      // Aircraft without alerts never have warnings, so only an info toast can appear for them.
      const panelOpen = !r.panel.hidden && !this.suite.settings.get('hudCollapsed');
      let strip = null;
      if (this.toastMsg && m.now < this.toastMsg.until) strip = { level: 'info', text: this.toastMsg.text };
      else if (top && !panelOpen) strip = { level: top.level, text: top.text + (m.warnings.length > 1 ? ` +${m.warnings.length - 1}` : '') };
      setHidden(r.strip, !strip);
      if (strip) { setText(r.strip, strip.text); setCls(r.strip, 'strip ' + strip.level); }

      if (r.panel.hidden) return;
      setText(r.phase, m.phase || '--');
      setHidden(r.waiting, !m.waiting);
      if (r.body.hidden) return;

      // Statistics-only mode for aircraft that do not get alerts
      const en = m.enabled;
      setHidden(r.tfcSec, !en);
      setHidden(r.chipTerr, !en);
      setHidden(r.chipCfg, !en);
      setHidden(r.settingsBox, !en);
      for (const n of r.moreAlertOnly) setHidden(n, !en);
      setHidden(r.unsup, en || m.waiting);
      if (!en && !m.waiting) setText(r.unsup, `ALERTS OFF · ${m.aircraft}: ${m.profile.reason}`);
      setText(r.profLbl, en ? 'Alerts for this aircraft' : 'Enable alerts for this aircraft');
      if (this.root.activeElement !== r.chkAircraft && r.chkAircraft.checked !== en) r.chkAircraft.checked = en;

      if (top) { setText(r.banner, top.text + (m.warnings.length > 1 ? `  (+${m.warnings.length - 1})` : '')); setCls(r.banner, 'banner ' + top.level); }
      setHidden(r.banner, !top);

      const s = m.snap;
      if (s) {
        setText(r.agl, s.aglFt == null ? 'n/a' : String(Math.round(s.aglFt)));
        setText(r.ias, String(Math.round(s.iasKt)));
        setText(r.vs, String(Math.round(s.vsFpm / 10) * 10));

        // Configuration (never guessed: unknown is shown as N/A or UNKNOWN)
        let gear, gc;
        if (!s.caps.gear) { gear = 'N/A'; gc = 'dim'; }
        else if (!s.caps.gearLearned) { gear = 'UNKNOWN'; gc = 'dim'; }
        else if (s.gearDown === true) { gear = 'DOWN'; gc = 'g'; }
        else if (s.gearDown === false) { gear = 'UP'; gc = ''; }
        else { gear = 'TRANSIT'; gc = 'a'; }
        if (m.gearUpActive) gc = 'r';
        setText(r.gear, gear); setCls(r.gear, 'v ' + gc);
        setText(r.flaps, s.flapsText == null ? 'N/A' : s.flapsText); setCls(r.flaps, 'v ' + (s.flapsText == null ? 'dim' : ''));
        const pb = s.parkingBrake;
        setText(r.brake, pb == null ? 'N/A' : pb ? 'ON' : 'OFF'); setCls(r.brake, 'v ' + (pb == null ? 'dim' : pb && !s.onGround ? 'r' : pb && m.configWarn ? 'a' : ''));
        const ap = s.autopilot;
        setText(r.ap, ap == null ? 'N/A' : ap ? 'ENGAGED' : 'OFF'); setCls(r.ap, 'v ' + (ap == null ? 'dim' : ap ? 'g' : ''));
      }
      if (en) {
        const tl = m.terrainLevel;
        setText(r.terr, tl >= 3 ? 'PULL UP' : tl === 2 ? 'WARNING' : tl === 1 ? 'CAUTION' : m.terrainMode);
        setCls(r.terr, 'v ' + (tl >= 2 ? 'r' : tl === 1 ? 'a' : m.terrainMode === 'FWD' ? 'g' : 'dim'));
        setText(r.cfgw, m.configWarn ? 'CHECK' : 'OK'); setCls(r.cfgw, 'v ' + (m.configWarn ? 'a' : 'g'));
      }

      // Flight plan: only what GeoFS actually provides
      const p = m.plan;
      if (p) {
        setText(r.route, `${p.origin ? p.origin + ' > ' : ''}${p.dest}`);
        setText(r.meta, `${p.n} WPT · ${Math.round(p.totalNm)} nm${p.next ? ' · NEXT ' + p.next : ''}`);
        setText(r.dist, m.distNm == null ? '' : `REM ${Math.round(m.distNm)} nm · ETE ${fmtDuration(m.eteMin)}`);
      } else {
        setText(r.route, 'NO FLIGHT PLAN LOADED'); setText(r.meta, ''); setText(r.dist, '');
      }

      if (en) {
        // Traffic
        const list = m.tcas.contacts;
        const sig = list.map((c) => `${c.id}${c.status}${Math.round(c.rangeNm * 10)}${Math.round(c.relAltFt / 100)}`).join('|');
        if (sig !== this._trafficSig) {
          this._trafficSig = sig;
          r.traffic.textContent = '';
          if (!list.length) r.traffic.appendChild(el('li', { class: 'dim', text: 'NO TRAFFIC' }));
          for (const c of list) {
            const hour = Math.round(c.relBearing / 30) || 12;
            const alt = Math.round(c.relAltFt / 100);
            const altText = alt === 0 ? 'LEVEL' : `${alt > 0 ? '+' : '-'}${String(Math.abs(alt)).padStart(2, '0')}`;
            r.traffic.appendChild(el('li', { class: 'st-' + c.status }, [
              el('span', { text: c.callsign.slice(0, 10) }),
              el('span', { text: `${hour}H ${c.rangeNm.toFixed(1)} ${altText} ${c.status}` }),
            ]));
          }
        }

        // Secondary
        setText(r.score, `Score ${Math.round(m.flightScore)}/100 · Comfort ${Math.round(m.comfort)}% ${m.comfortLabel}`);
        setText(r.comfortNote, m.comfortReason || '');
        const vsp = m.vspeeds;
        setText(r.vspd, vsp.vr > 0 ? `V1 ${vsp.v1} · VR ${vsp.vr}${vsp.auto ? ' (learned)' : ''}` : 'V-speeds not set (learned after first takeoff)');
        if (this.root.activeElement !== r.v1 && this.root.activeElement !== r.vr) {
          const a = String(vsp.v1 || ''), b = String(vsp.vr || '');
          if (r.v1.value !== a) r.v1.value = a;
          if (r.vr.value !== b) r.vr.value = b;
        }
        const L = m.landing;
        setText(r.landing, L ? `Landing ${L.vsFpm} fpm · ${L.peakG.toFixed(1)} G · ${L.grade}${L.bounce ? ' · bounced' : ''}${L.distToDestNm != null && m.plan ? ` · ${L.distToDestNm} nm to dest` : ''}` : 'No landing yet');
        r.btnSpoil.setAttribute('aria-pressed', String(m.spoilerArmed));
        setText(r.btnSpoil, `Spoilers: ${m.spoilerArmed ? 'ARMED' : 'DISARMED'} (Shift+B)`);
        setText(r.audioHint, m.audio.hint);
      }
      if (s && s.caps) {
        const missing = Object.entries(s.caps).filter(([k, v]) => v === false && k !== 'gearLearned').map(([k]) => k);
        setText(r.caps, `${m.aircraft} · missing: ${missing.length ? missing.join(', ') : 'none'}${en ? ' · terrain: ' + m.terrainStatus : ''}`);
      }
      if (this.logDirty && en) {
        this.logDirty = false;
        r.log.textContent = '';
        for (const line of this.logLines.slice(-6)) r.log.appendChild(el('li', { text: line }));
        r.log.scrollTop = r.log.scrollHeight;
      }
    }
  }

  /* ==========================================================================
   * 15. Suite: wiring, main loop, public API
   * ======================================================================== */
  function newLeg() {
    return { blockOffT: null, liftoffT: null, touchdownT: null, blockOnT: null, landed: false, complete: false, atDest: false, landing: null };
  }

  class Suite {
    constructor() {
      this.bus = new Bus();
      this.settings = new Settings();
      this.vspeeds = new VSpeeds();
      this.aircraftProfile = new AircraftProfile();
      this.profile = null;          // result of AircraftProfile.evaluate for the current aircraft
      this.profileKey = null;
      this.manualHud = false;       // statistics panel opened by hand on an aircraft without alerts
      this.telemetry = new Telemetry();
      this.audio = new AudioManager(this.settings, this.bus);
      this.scoring = new Scoring(this.bus);
      this.phase = new PhaseMachine(this.bus);
      this.dispatch = new Dispatch(this.bus);
      const deps = {
        audio: this.audio, settings: this.settings, bus: this.bus, scoring: this.scoring, vspeeds: this.vspeeds, dispatch: this.dispatch,
        assumeRetractable: () => !!(this.profile && this.profile.assumeRetractable),
      };
      this.callouts = new Callouts(deps);
      this.gpws = new Gpws(deps);
      this.gearmon = new TakeoffGearMonitor(deps);
      this.config = new ConfigMonitor(deps);
      this.approach = new ApproachMonitor(deps);
      this.tcas = new Tcas(deps);
      this.spoilers = new Spoilers(deps);
      this.pa = new CabinPA(deps);
      this.debrief = new Debrief(deps);
      this.leg = newLeg();
      this.snap = null;
      this.health = {};
      this.lastRender = -1e9;
      this.lastPlanPoll = -1e9;
      this.lastAlert = null;
      this.timer = null;
      this.destroyed = false;
      this.hud = null;
      this.testMode = !!window.__GEOFS_CIV_TEST__;

      this.bus.on('phase', (e) => this._onPhase(e));
      this.bus.on('liftoff', (e) => this._onLiftoff(e));
      this.bus.on('touchdown', (e) => this._onTouchdown(e));
      this.bus.on('goaround', (e) => this._onGoAround(e));
      this.bus.on('landing', (r) => { this.leg.landing = r; });
      this.bus.on('flightplan', (p) => this._onPlan(p));
      this.bus.on('log', (e) => this.hud && this.hud.pushLog(e.text));
      this.bus.on('alert', (a) => { this.lastAlert = a; if (this.hud) this.hud.pushLog(`${a.src}: ${a.text}`); });
      this.bus.on('spoken', (e) => { if (this.hud && e.voice === 'gpws') this.hud.pushLog(`"${e.text}"`); });
      this.bus.on('penalty', (e) => { if (this.hud) this.hud.pushLog(`-${e.pts} ${e.reason}`); });

      this._keydown = (e) => this._onKey(e, true);
      this._keyup = (e) => this._onKey(e, false);
      this._unlock = () => this.audio.unlock();
      this._swallowB = false;
    }

    /** True when alerts, voices, TCAS and scoring apply to the current aircraft. */
    get enabled() { return !!(this.profile && this.profile.enabled); }

    /** Whether the panel should be shown: the saved preference for airliners, a manual toggle for everything else. */
    hudWanted() { return this.enabled ? !!this.settings.get('hudVisible') : this.manualHud; }

    start() {
      if (document.body) {
        this.hud = new Hud(this);
        this.hud.mount();
        if (window.innerWidth < 600 && !Store.get(SETTINGS_KEY, null)) { this.settings.set('hudCollapsed', true); this.hud.applyVisibility(); }
      }
      window.addEventListener('keydown', this._keydown, true);
      window.addEventListener('keyup', this._keyup, true);
      for (const t of ['pointerdown', 'keydown', 'touchstart']) window.addEventListener(t, this._unlock, { passive: true });
      if (!this.testMode) this.timer = setInterval(() => this.tick(performance.now()), 100);
      log.info(`v${VERSION} started`);
    }

    destroy() {
      this.destroyed = true;
      clearInterval(this.timer);
      window.removeEventListener('keydown', this._keydown, true);
      window.removeEventListener('keyup', this._keyup, true);
      for (const t of ['pointerdown', 'keydown', 'touchstart']) window.removeEventListener(t, this._unlock);
      this.settings.flush();
      this.audio.destroy();
      if (this.hud) this.hud.unmount();
    }

    _run(name, fn) {
      const h = this.health[name] || (this.health[name] = { errs: 0, offUntil: 0 });
      const t = performance.now();
      if (!this.testMode && t < h.offUntil) return;
      try { fn(); h.errs = 0; } catch (e) {
        h.errs++;
        reportError(name, e);
        if (this.testMode) throw e;
        if (h.errs >= 5) { h.errs = 0; h.offUntil = t + 30000; this.bus.emit('log', { text: `${name} paused after repeated errors` }); }
      }
    }

    _isPaused() {
      const g = window.geofs;
      const p = g && g.pause;
      return typeof p === 'boolean' || typeof p === 'number' ? !!p : false;
    }

    tick(now) {
      if (this.destroyed) return;
      this.audio.setTime(now);
      if (this._isPaused()) return;
      this._run('plan', () => { if (now - this.lastPlanPoll >= 2000) { this.lastPlanPoll = now; this.dispatch.poll(); } });
      let s = null;
      this._run('telemetry', () => { s = this.telemetry.read(now); });
      if (!s) { this._render(now, null); return; }
      this.snap = s;

      // Which aircraft do the alerts apply to? Everything else gets statistics only.
      const prevProfile = this.profile;
      const prof = this.aircraftProfile.evaluate(s.aircraftKey, s.aircraftName);
      this.profile = prof;
      if (this.profileKey !== s.aircraftKey) this.manualHud = false;
      const changedAircraft = this.profileKey !== s.aircraftKey;
      this.profileKey = s.aircraftKey;
      if (s.aircraftChanged || s.teleported) this._resetModules(s.aircraftChanged ? 'aircraft' : 'teleport');
      else if (prevProfile && prevProfile.enabled !== prof.enabled) this._resetModules('profile');
      if ((changedAircraft || !prevProfile || prevProfile.enabled !== prof.enabled) && this.hud) this.hud.applyVisibility();

      this._run('phase', () => this.phase.update(s, now));
      if (this.enabled) {
        const phase = this.phase.phase;
        this._run('callouts', () => this.callouts.tick(s, phase, now));
        this._run('gpws', () => this.gpws.tick(s, phase, now));
        this._run('gearmon', () => this.gearmon.tick(s, phase, now));
        this._run('config', () => this.config.tick(s, phase, now));
        this._run('approach', () => this.approach.tick(s, phase, now));
        this._run('tcas', () => this.tcas.tick(s, now));
        this._run('spoilers', () => this.spoilers.tick(s, phase, now));
        this._run('scoring', () => this.scoring.observe(s, phase, s.dt, now));
        this._run('pa', () => this.pa.tick(s));
        this._run('debrief', () => this.debrief.tick(s, now));
        this._run('stats', () => {
          const l = this.leg;
          l.maxBank = Math.max(l.maxBank || 0, Math.abs(s.bankDeg || 0));
        });
        this.audio.pump();
      }
      this._render(now, s);
    }

    _render(now, s) {
      if (!this.hud || now - this.lastRender < 250) return;
      this.lastRender = now;
      this._run('hud', () => this.hud.render(this._model(now, s)));
    }

    /** Active warnings, most severe first. Persistent states (terrain, gear, RA, config) stay until they clear. */
    _warnings(now) {
      if (!this.enabled) return [];
      const w = [];
      const ra = this.tcas.ra;
      if (ra) w.push({ level: 'warning', pri: 100, text: `TCAS RA: ${ra.sense}${ra.complied ? ' (COMPLYING)' : ''}` });
      const tl = this.gpws.terrain.level;
      if (tl >= 3) w.push({ level: 'warning', pri: 99, text: 'PULL UP' });
      else if (tl === 2) w.push({ level: 'warning', pri: 98, text: 'TERRAIN, PULL UP' });
      else if (tl === 1) w.push({ level: 'caution', pri: 80, text: 'TERRAIN' });
      if (this.gearmon.active) w.push({ level: 'warning', pri: 90, text: 'GEAR UP' });
      for (const r of this.config.reasons) w.push({ level: 'caution', pri: 60, text: 'CONFIG: ' + r.toUpperCase() });
      const a = this.lastAlert;
      if (a && now - a.t < 5000 && a.src !== 'GEAR') {
        w.push({ level: a.level, pri: a.level === 'warning' ? 95 : a.level === 'caution' ? 70 : 10, text: `${a.src}: ${a.text}`.toUpperCase() });
      }
      w.sort((x, y) => y.pri - x.pri);
      return w;
    }

    _model(now, s) {
      const en = this.enabled;
      const ra = this.tcas.ra;
      const pl = this.dispatch.plan;
      let plan = null;
      let progress = null;
      if (pl) {
        progress = s ? this.dispatch.progress(s) : null;
        plan = {
          origin: pl.wpts.length > 1 ? this.dispatch.label(pl.wpts[0]) : null,
          dest: this.dispatch.label(pl.wpts[pl.wpts.length - 1]),
          n: pl.wpts.length, totalNm: pl.totalNm,
          next: progress ? this.dispatch.label(progress.next) : null,
        };
      }
      return {
        now, snap: s, waiting: !s, phase: this.phase.phase, aircraft: s ? s.aircraftName : '',
        enabled: en, profile: this.profile || { auto: false, reason: 'aircraft not recognised', overridden: false },
        plan, distNm: progress ? progress.remNm : null, eteMin: progress && s && s.gsKt > 120 ? (progress.remNm / s.gsKt) * 60 : null,
        flightScore: this.scoring.flight, comfort: this.scoring.comfort, comfortLabel: this.scoring.comfortLabel(),
        comfortReason: this.scoring.comfortReason,
        spoilerArmed: this.spoilers.armed,
        vspeeds: s ? this.vspeeds.get(s.aircraftKey) : { v1: 0, vr: 0, auto: false },
        tcas: { contacts: en ? this.tcas.contacts : [] }, ra: en && ra ? { sense: ra.sense, complied: ra.complied } : null,
        landing: this.debrief.last, audio: this.audio.status(),
        warnings: this._warnings(now),
        terrainLevel: this.gpws.terrain.level, terrainMode: this.gpws.terrain.mode(), terrainStatus: this.gpws.terrain.probe.status,
        gearUpActive: en && this.gearmon.active, configWarn: en && this.config.reasons.length > 0,
      };
    }

    _resetModules(reason) {
      this.phase.reset(); this.callouts.reset(); this.gpws.reset(); this.gearmon.reset(); this.config.reset(); this.approach.reset();
      this.tcas.reset(); this.spoilers.reset(); this.debrief.reset();
      this.audio.cancelAll();
      this.lastAlert = null;
      if (reason === 'aircraft' || reason === 'profile') this._newLeg(reason);
      this.bus.emit('log', { text: `Reset (${reason})` });
    }

    _newLeg(reason) {
      this.scoring.reset();
      this.leg = newLeg();
      this.pa.resetLeg();
      this.debrief.reset();
      this.callouts.reset();
      this.bus.emit('log', { text: `New leg (${reason})` });
    }

    _onPlan(p) {
      if (!p) { this.bus.emit('log', { text: 'Flight plan cleared' }); return; }
      const w = p.wpts;
      this.bus.emit('log', { text: `Flight plan: ${this.dispatch.label(w[0])} to ${this.dispatch.label(w[w.length - 1])}, ${w.length} waypoints` });
    }

    _onPhase(ev) {
      if (!this.enabled) return;
      const s = this.snap;
      if (ev.from === PHASE.PARKED && ev.to === PHASE.TAXI && this.leg.complete) this._newLeg('new flight');
      if (ev.from === PHASE.PARKED && ev.to === PHASE.TAXI && !this.leg.blockOffT) this.leg.blockOffT = Date.now();
      if (ev.to === PHASE.TAKEOFF) this.callouts.onTakeoffStart();
      if (s) this.pa.onPhase(ev, s);
      if (ev.to === PHASE.PARKED && this.leg.landed && !this.leg.complete) {
        const d = s && this.dispatch.plan ? this.dispatch.remainingNm(s) : null;
        this.leg.complete = true;
        this.leg.blockOnT = Date.now();
        this.leg.atDest = !!(d != null && d < 10);
        this.pa.arrival();
        this.bus.emit('log', { text: `Flight complete. Score ${Math.round(this.scoring.flight)}, comfort ${Math.round(this.scoring.comfort)}%` });
        this._saveHistory();
      }
      this.bus.emit('log', { text: `Phase: ${ev.to}` });
    }

    _onLiftoff(ev) {
      if (!this.enabled) return;
      this.leg.liftoffT = Date.now();
      const s = this.snap;
      if (s) this.vspeeds.learn(s.aircraftKey, ev.iasKt);
      this.callouts.reset();
      this.callouts.armPosRate(ev.t);
      this.gpws.onLiftoff(ev.t);
      this.gearmon.onLiftoff(ev.t);
      this.approach.reset();
    }

    _onTouchdown(ev) {
      if (!this.enabled) return;
      this.leg.landed = true;
      this.leg.touchdownT = Date.now();
      this.gearmon.disarm();
      this.spoilers.onTouchdown(ev, ev.t);
      if (this.snap) this.debrief.onTouchdown(ev, this.snap);
    }

    _onGoAround(ev) {
      if (!this.enabled) return;
      this.callouts.reset();
      this.callouts.armPosRate(ev.t);   // positive-rate call is normal in a go-around
      this.gearmon.disarm();            // gear is expected down at the start of a go-around: no gear-up warning
      this.approach.reset();
      this.scoring.penalty('goaround', 1, 'Go-around', performance.now(), 30000);
      this.bus.emit('log', { text: 'Go-around' });
    }

    setHudVisible(v) {
      if (this.enabled) this.settings.set('hudVisible', !!v);
      else this.manualHud = !!v;
      if (this.hud) {
        this.hud.applyVisibility();
        if (!v) this.hud.toast('HUD hidden · Alt+Shift+H to restore', 3000);
      }
    }

    /** Turn alerts on or off for the current aircraft, overriding the automatic airliner check. */
    setAircraftEnabled(v) {
      const s = this.snap;
      if (!s || !this.profile) return;
      if (!!v === this.profile.auto) this.aircraftProfile.setOverride(s.aircraftKey, null);
      else this.aircraftProfile.setOverride(s.aircraftKey, !!v);
      this.bus.emit('log', { text: `Alerts ${v ? 'enabled' : 'disabled'} for ${s.aircraftName}` });
      if (this.snap) this.tick(performance.now());
    }

    _onKey(e, down) {
      const path = typeof e.composedPath === 'function' ? e.composedPath() : [];
      const t = path[0] || e.target;
      const typing = t && (/^(INPUT|TEXTAREA|SELECT)$/.test(t.tagName) || t.isContentEditable);
      if (e.code === 'KeyB' && !down && this._swallowB) {
        this._swallowB = false;
        e.preventDefault(); e.stopImmediatePropagation();
        return;
      }
      if (!down || typing || e.repeat) return;
      if (e.code === 'KeyB' && e.shiftKey && !e.ctrlKey && !e.altKey && !e.metaKey) {
        if (!this.enabled) return;     // not an airliner: leave the key to GeoFS
        e.preventDefault(); e.stopImmediatePropagation();
        this._swallowB = true;
        this.spoilers.toggleArm();
      } else if (e.code === 'KeyH' && e.shiftKey && e.altKey && !e.ctrlKey && !e.metaKey) {
        e.preventDefault(); e.stopImmediatePropagation();
        this.setHudVisible(!this.hudWanted());
      }
    }

    setVSpeeds(v1, vr) {
      if (!this.snap) return;
      this.vspeeds.set(this.snap.aircraftKey, v1, vr, false);
    }

    pirepText() {
      const l = this.leg, s = this.snap, pl = this.dispatch.plan;
      const mins = (a, b) => (a && b ? (b - a) / 60000 : null);
      const lines = ['GeoFS Civil Aviation Suite - PIREP'];
      if (pl) {
        const w = pl.wpts;
        lines.push(`Route: ${this.dispatch.label(w[0])} -> ${this.dispatch.label(w[w.length - 1])}, ${w.length} waypoints, ${Math.round(pl.totalNm)} nm (GeoFS flight plan)`);
      } else lines.push('Route: no flight plan loaded');
      if (s) lines.push(`Aircraft: ${s.aircraftName}`);
      lines.push(`Block time: ${fmtDuration(mins(l.blockOffT, l.blockOnT || Date.now()))}   Air time: ${fmtDuration(mins(l.liftoffT, l.touchdownT))}`);
      const L = this.debrief.last;
      if (L) lines.push(`Landing: ${L.vsFpm} fpm, ${L.peakG.toFixed(1)} G, ${L.grade}${L.bounce ? ', bounced' : ''}`);
      lines.push(`Flight score: ${Math.round(this.scoring.flight)}/100   Passenger comfort: ${Math.round(this.scoring.comfort)}% (${this.scoring.comfortLabel()})`);
      if (this.scoring.items.length) {
        lines.push('Deductions:');
        for (const it of this.scoring.items.slice(-12)) lines.push(` - ${it.reason} (-${it.pts})`);
      }
      return lines.join('\n');
    }

    copyPirep() {
      const text = this.pirepText();
      const done = () => this.bus.emit('log', { text: 'PIREP copied to clipboard' });
      try {
        if (navigator.clipboard && navigator.clipboard.writeText) { navigator.clipboard.writeText(text).then(done, () => log.info(text)); return; }
      } catch (_) { /* ignore */ }
      log.info(text);
      this.bus.emit('log', { text: 'PIREP printed to the console' });
    }

    _saveHistory() {
      const h = Store.get(HISTORY_KEY, []);
      const list = Array.isArray(h) ? h : [];
      list.push({ at: Date.now(), pirep: this.pirepText() });
      Store.set(HISTORY_KEY, list.slice(-20));
    }

    probeFlightPlan() {
      const g = window.geofs;
      const fp = g && g.flightPlan;
      const info = { present: !!fp, keys: fp && typeof fp === 'object' ? Object.keys(fp) : [], arrays: {}, sample: null, readerSource: this.dispatch.source, parsedWaypoints: this.dispatch.plan ? this.dispatch.plan.wpts.length : 0 };
      if (fp && typeof fp === 'object') {
        for (const k of Object.keys(fp)) {
          const v = fp[k];
          if (Array.isArray(v)) {
            info.arrays[k] = v.length;
            if (v.length && !info.sample) info.sample = { key: k, firstEntry: v[0] && typeof v[0] === 'object' ? Object.keys(v[0]) : typeof v[0] };
          }
        }
      }
      console.log(TAG, 'flight plan probe', info);
      return info;
    }

    probeTerrain() {
      const g = window.geofs;
      const t = this.gpws.terrain;
      const info = {
        status: t.probe.status, mode: t.mode(), source: t.probe.modes[t.probe.modeIdx], offsetM: t.probe.delta,
        hasGetGroundAltitude: !!(g && typeof g.getGroundAltitude === 'function'),
        hasCesiumGlobeHeight: !!(g && g.api && g.api.viewer && g.api.viewer.scene && g.api.viewer.scene.globe && typeof g.api.viewer.scene.globe.getHeight === 'function'),
        level: t.level, forward: t.fwd, trend: t.trend,
      };
      console.log(TAG, 'terrain probe', info);
      return info;
    }

    debug() {
      const s = this.snap;
      const info = {
        version: VERSION, phase: this.phase.phase, snapshot: s,
        aircraftProfile: this.profile, alertsEnabled: this.enabled,
        multiplayerUsers: listMultiplayerUsers().length, tcasContacts: this.tcas.contacts,
        spoilers: { available: this.spoilers.available(), target: this.spoilers._target(), deployed: this.spoilers.deployed() },
        terrain: { mode: this.gpws.terrain.mode(), status: this.gpws.terrain.probe.status, level: this.gpws.terrain.level },
        gearWarning: { armed: this.gearmon.armed, active: this.gearmon.active },
        flightPlan: this.dispatch.plan ? { waypoints: this.dispatch.plan.wpts.length, source: this.dispatch.source } : null,
        animationValueKeys: window.geofs && geofs.animation && geofs.animation.values ? Object.keys(geofs.animation.values) : [],
        audio: this.audio.status(),
        audioDropped: this.audio.dropped.slice(-10),
      };
      console.log(TAG, info);
      return info;
    }

    audioReport() {
      const r = this.audio.report();
      console.log(TAG, 'audio base:', r.base, '| configured:', r.configured, '| browser-speech fallback:', r.speechFallback, '| last error:', r.lastError || 'none');
      if (console.table) console.table(r.rows.map((x) => ({ file: x.file, state: x.state, url: x.url })));
      if (r.dropped.length) console.log(TAG, 'recent items that did not play:', r.dropped);
      return r;
    }
  }

  /* ==========================================================================
   * 16. Bootstrap
   * ======================================================================== */
  function createApi(suite) {
    return {
      version: VERSION,
      suite,
      debug: () => suite.debug(),
      probeFlightPlan: () => suite.probeFlightPlan(),
      probeTerrain: () => suite.probeTerrain(),
      audioReport: () => suite.audioReport(),
      destroy: () => { suite.destroy(); if (window.GeoFSCivSuite && window.GeoFSCivSuite.suite === suite) delete window.GeoFSCivSuite; },
      exportLog: () => suite.pirepText(),
      setDecisionHeight: (ft) => suite.settings.set('decisionHeight', Number(ft)),
      setVSpeeds: (v1, vr) => suite.setVSpeeds(Number(v1), Number(vr)),
      setAircraftEnabled: (v) => suite.setAircraftEnabled(!!v),
      toggleHud: () => suite.setHudVisible(!suite.hudWanted()),
    };
  }

  function boot() {
    let tries = 0;
    const iv = setInterval(() => {
      tries++;
      const g = window.geofs;
      const ready = g && g.aircraft && g.aircraft.instance && g.animation && g.animation.values && document.body;
      if (ready) {
        clearInterval(iv);
        try {
          const suite = new Suite();
          window.GeoFSCivSuite = createApi(suite);
          suite.start();
        } catch (e) { log.error('start failed', e); }
      } else if (tries > 900) {
        clearInterval(iv);
        log.warn('GeoFS was not detected on this page');
      }
    }, 1000);
    if (window.__GEOFS_CIV_TEST__) {
      clearInterval(iv);
      const suite = new Suite();
      window.GeoFSCivSuite = createApi(suite);
      suite.start();
    }
  }

  boot();
})();
