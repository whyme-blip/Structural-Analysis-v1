/**
 * structural-analysis.js (v2.5.1-release-candidate)
 * Standalone, zero-dependency, DOM-free structural geology analysis engine.
 * UMD/CJS compatible for GeoLogger (PWA / APK / AAB) and Node verification.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory();
  } else {
    root.GeoStructAnalysis = factory();
  }
})(typeof globalThis !== 'undefined' ? globalThis : this, function () {
  'use strict';

  const ENGINE_VERSION = '2.5.1-release-candidate';
  const MAX_QUALITY_SCORE = 95; // Non-probabilistic heuristic cap; never 100%
  const ALLOWED_GENERATIONS = new Set(['F1', 'F2', 'F3', 'S3']);

  const PIPELINE_STAGES = [
    'Import', 'Validation', 'Geometry Routing', 'Domain Partitioning',
    'Phase Partitioning', 'Tensor Analysis', 'Eigenvalue Analysis', 'Woodcock Analysis',
    'Fabric Classification', 'Suitability Filter', 'Processor Selection', 'Beta-axis Calculation',
    'Bootstrap', 'Fisher Statistics', 'Measured Fold Axis Comparison', 'Measured Lineation Comparison',
    'Evidence Matrix', 'Confidence Assessment', 'Recommendations Engine', 'Limitations Engine',
    'Geological Interpretation', 'Regional Structural Evolution', 'Render Report'
  ];

  const PHASE_MAP = {
    F1: { plane: 'S0', foldAxis: 'FA1', lineation: 'L1', refoldingNote: 'Primary bedding (S0) folded during F1' },
    F2: { plane: 'S1', foldAxis: 'FA2', lineation: 'L2', refoldingNote: 'F1 foliation/fabric (S1) refolded during F2' },
    F3: { plane: 'S2', foldAxis: 'FA3', lineation: 'L3', refoldingNote: 'F2 fabric (S2) refolded during F3' }
  };

  const STRUCTURE_META = {
    S0: { kind: 'plane', defaultPhase: 'F1', axial: true },
    S1: { kind: 'plane', defaultPhase: 'F2', axial: true },
    S2: { kind: 'plane', defaultPhase: 'F3', axial: true },
    S3: { kind: 'plane', defaultPhase: 'S3', axial: true },
    L1: { kind: 'lineation', defaultPhase: 'F1', axial: false },
    L2: { kind: 'lineation', defaultPhase: 'F2', axial: false },
    L3: { kind: 'lineation', defaultPhase: 'F3', axial: false },
    FA1: { kind: 'fold_axis', defaultPhase: 'F1', axial: true },
    FA2: { kind: 'fold_axis', defaultPhase: 'F2', axial: true },
    FA3: { kind: 'fold_axis', defaultPhase: 'F3', axial: true }
  };

  const HEADER_ALIASES = {
    station: ['station', 'station_id', 'stationid', 'loc', 'location'],
    latitude: ['latitude', 'lat', 'y'],
    longitude: ['longitude', 'lon', 'lng', 'long', 'x'],
    structure: ['structure', 'struct', 'type', 'measurement_type'],
    strike: ['strike', 'trend', 'azimuth', 'az'],
    dip: ['dip', 'plunge'],
    generation: ['generation', 'gen', 'phase', 'deformation_phase'],
    domain: ['domain', 'structural_domain', 'sector'],
    lithology: ['lithology', 'lith', 'rock', 'rock_type'],
    younging: ['younging', 'facing', 'way_up']
  };

  const REQUIRED_HEADERS = ['station', 'structure', 'strike', 'dip'];

  // ---------------------------------------------------------------------------
  // Deterministic PRNG, Hashing & Cycle-Safe Deep Freeze
  // ---------------------------------------------------------------------------
  function createRng(seed) {
    let a = (Number.isInteger(seed) ? seed : 133742) >>> 0;
    return function next() {
      a |= 0;
      a = (a + 0x6d2b79f5) | 0;
      let t = Math.imul(a ^ (a >>> 15), 1 | a);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }

  function hashString(str) {
    let h = 2166136261 >>> 0;
    const s = String(str || '');
    for (let i = 0; i < s.length; i++) {
      h ^= s.charCodeAt(i);
      h = Math.imul(h, 16777619);
    }
    return h >>> 0;
  }

  function safeDeriveSeed(input, explicitSeed) {
    if (explicitSeed !== undefined && explicitSeed !== null) {
      const n = Number(explicitSeed);
      if (Number.isInteger(n)) return n >>> 0;
    }
    if (typeof input === 'string') return hashString(input);
    if (Array.isArray(input)) {
      const seen = new WeakSet();
      const walk = (val) => {
        if (val === null || val === undefined) return '';
        if (typeof val === 'bigint') return `${val.toString()}n`;
        if (typeof val !== 'object') return String(val);
        if (seen.has(val)) return '[Circular]';
        seen.add(val);
        if (Array.isArray(val)) return `[${val.map(walk).join(',')}]`;
        return `{${Object.keys(val).sort().map((k) => `${k}:${walk(val[k])}`).join(',')}}`;
      };
      try {
        return hashString(walk(input));
      } catch (_) {
        return 133742;
      }
    }
    return 133742;
  }

  function deepFreezeSafe(value, seen = new WeakSet()) {
    if (value === null || typeof value !== 'object') return value;
    if (seen.has(value)) return value;
    seen.add(value);
    if (Array.isArray(value)) {
      for (let i = 0; i < value.length; i++) deepFreezeSafe(value[i], seen);
    } else {
      for (const key of Object.keys(value)) deepFreezeSafe(value[key], seen);
    }
    return Object.freeze(value);
  }

  function normalizeKey(key) {
    return String(key || '').toLowerCase().replace(/[^a-z0-9]/g, '_').replace(/^_+|_+$/g, '');
  }

  function normalizeOptions(options = {}) {
    const safeOpts = options && typeof options === 'object' ? options : {};
    const approvedMismatchLines = Array.from(
      new Set(
        (Array.isArray(safeOpts.approvedMismatchLines) ? safeOpts.approvedMismatchLines : [])
          .map((n) => Number(n))
          .filter((n) => Number.isInteger(n) && n > 0)
      )
    );
    return {
      convention: safeOpts.convention === 'dipdir' ? 'dipdir' : 'rhr',
      mismatchPolicy: safeOpts.mismatchPolicy === 'reject' ? 'reject' : 'warn',
      requireMismatchApproval: safeOpts.requireMismatchApproval === undefined ? true : Boolean(safeOpts.requireMismatchApproval),
      approvedMismatchLines,
      freezeSnapshot: safeOpts.freezeSnapshot === undefined ? true : Boolean(safeOpts.freezeSnapshot),
      bootstrapMode: ['auto', 'station', 'record'].includes(safeOpts.bootstrapMode) ? safeOpts.bootstrapMode : 'auto',
      includeUnreliableBootstrap: Boolean(safeOpts.includeUnreliableBootstrap),
      minBootstrapValidRatio: Number.isFinite(Number(safeOpts.minBootstrapValidRatio))
        ? Math.max(0.1, Math.min(1, Number(safeOpts.minBootstrapValidRatio)))
        : 0.5,
      clusterThreshold: Number.isFinite(Number(safeOpts.clusterThreshold))
        ? Math.max(1.0, Math.min(10, Number(safeOpts.clusterThreshold)))
        : 1.2,
      degeneracyThreshold: Number.isFinite(Number(safeOpts.degeneracyThreshold))
        ? Math.max(0.005, Math.min(0.5, Number(safeOpts.degeneracyThreshold)))
        : 0.05,
      maxCorrectableErrors: Number.isFinite(Number(safeOpts.maxCorrectableErrors))
        ? Math.max(0, Math.floor(Number(safeOpts.maxCorrectableErrors)))
        : 3,
      driftToleranceMeters: Number.isFinite(Number(safeOpts.driftToleranceMeters))
        ? Math.max(0, Number(safeOpts.driftToleranceMeters))
        : 50,
      bootstrapIterations: Number.isFinite(Number(safeOpts.bootstrapIterations))
        ? Math.max(1000, Math.floor(Number(safeOpts.bootstrapIterations)))
        : 1000,
      domainFilter: typeof safeOpts.domainFilter === 'string' && safeOpts.domainFilter.trim()
        ? safeOpts.domainFilter.trim()
        : 'ALL',
      bootstrapSeed: safeOpts.bootstrapSeed
    };
  }

  // ---------------------------------------------------------------------------
  // Header Normalization (Shared by CSV & Object-Array Imports)
  // ---------------------------------------------------------------------------
  function mapHeaderIndices(rawHeaders) {
    const headerMap = {};
    const collisions = [];
    rawHeaders.forEach((h, idx) => {
      const norm = normalizeKey(h);
      for (const [canonical, aliases] of Object.entries(HEADER_ALIASES)) {
        if (aliases.includes(norm)) {
          if (canonical in headerMap) {
            collisions.push({ canonical, header: h, index: idx });
          } else {
            headerMap[canonical] = idx;
          }
        }
      }
    });
    return { headerMap, collisions };
  }

  function normalizeObjectRows(rawObjects) {
    const missingHeaderRows = [];
    const rows = rawObjects.map((obj, idx) => {
      const line = Number.isFinite(Number(obj?._line)) ? Number(obj._line) : idx + 2;
      const out = { _line: line };
      const present = new Set();
      for (const [k, v] of Object.entries(obj || {})) {
        if (k === '_line') continue;
        const norm = normalizeKey(k);
        for (const [canonical, aliases] of Object.entries(HEADER_ALIASES)) {
          if (aliases.includes(norm) && !(canonical in out)) {
            out[canonical] = v === null || v === undefined ? '' : String(v).trim();
            present.add(canonical);
          }
        }
      }
      const missing = REQUIRED_HEADERS.filter((req) => !present.has(req));
      if (missing.length > 0) missingHeaderRows.push({ line, missing });
      return out;
    });
    const headers = rows.length > 0 ? Object.keys(rows[0]).filter((k) => k !== '_line') : [];
    const errors = missingHeaderRows.length > 0
      ? [{ code: 'MISSING_REQUIRED_HEADERS', line: missingHeaderRows[0].line, message: `Missing required fields: ${missingHeaderRows[0].missing.join(', ')}.` }]
      : [];
    return { headers, rows, errors, warnings: [] };
  }

  // ---------------------------------------------------------------------------
  // RFC-4180 CSV Parser
  // ---------------------------------------------------------------------------
  function parseCsvRFC4180(input) {
    const errors = [];
    const warnings = [];
    if (typeof input !== 'string' || input.trim().length === 0) {
      errors.push({ code: 'EMPTY_CSV', line: 1, message: 'CSV input is empty.' });
      return { headers: [], rows: [], errors, warnings };
    }
    const text = input.replace(/^\uFEFF/, '');
    const records = [];
    let currentRow = [];
    let field = '';
    let inQuotes = false;
    let justClosedQuote = false;
    let rowStartLine = 1;
    let line = 1;
    let i = 0;

    while (i < text.length) {
      const ch = text[i];
      const next = text[i + 1];
      if (inQuotes) {
        if (ch === '"' && next === '"') { field += '"'; i += 2; continue; }
        if (ch === '"') { inQuotes = false; justClosedQuote = true; i += 1; continue; }
        if (ch === '\r' && next === '\n') { field += '\n'; line += 1; i += 2; continue; }
        if (ch === '\n' || ch === '\r') { field += '\n'; line += 1; i += 1; continue; }
        field += ch; i += 1; continue;
      }
      if (justClosedQuote) {
        if (ch === ' ' || ch === '\t') { i += 1; continue; }
        if (ch === ',') { justClosedQuote = false; currentRow.push(field.trim()); field = ''; i += 1; continue; }
        if ((ch === '\r' && next === '\n') || ch === '\n' || ch === '\r') {
          justClosedQuote = false; currentRow.push(field.trim()); records.push({ line: rowStartLine, cells: currentRow });
          currentRow = []; field = ''; line += 1; rowStartLine = line; i += ch === '\r' && next === '\n' ? 2 : 1; continue;
        }
        errors.push({ code: 'INVALID_TRAILING_QUOTE_CHARS', line, message: `Invalid character "${ch}" after closing quote on line ${line}.` });
        return { headers: [], rows: [], errors, warnings };
      }
      if (ch === '"' && field.length === 0) { inQuotes = true; i += 1; continue; }
      if (ch === ',') { currentRow.push(field.trim()); field = ''; i += 1; continue; }
      if (ch === '\r' && next === '\n') {
        currentRow.push(field.trim()); records.push({ line: rowStartLine, cells: currentRow });
        currentRow = []; field = ''; line += 1; rowStartLine = line; i += 2; continue;
      }
      if (ch === '\n' || ch === '\r') {
        currentRow.push(field.trim()); records.push({ line: rowStartLine, cells: currentRow });
        currentRow = []; field = ''; line += 1; rowStartLine = line; i += 1; continue;
      }
      field += ch; i += 1;
    }

    if (inQuotes) {
      errors.push({ code: 'UNCLOSED_QUOTE', line: rowStartLine, message: 'Malformed CSV: unclosed quoted field.' });
      return { headers: [], rows: [], errors, warnings };
    }
    if (field.length > 0 || currentRow.length > 0) {
      currentRow.push(field.trim());
      records.push({ line: rowStartLine, cells: currentRow });
    }
    const nonEmpty = records.filter((r) => r.cells.some((c) => c !== ''));
    if (nonEmpty.length < 2) {
      errors.push({ code: 'MISSING_ROWS', line: 1, message: 'CSV must include header and at least one row.' });
      return { headers: nonEmpty[0]?.cells || [], rows: [], errors, warnings };
    }
    const rawHeaders = nonEmpty[0].cells;
    const { headerMap, collisions } = mapHeaderIndices(rawHeaders);
    for (const c of collisions) {
      warnings.push({
        code: 'DUPLICATE_HEADER_ALIAS',
        line: nonEmpty[0].line,
        message: `Duplicate alias "${c.header}" for "${c.canonical}" ignored at column ${c.index + 1}.`
      });
    }
    const missingRequired = REQUIRED_HEADERS.filter((req) => !(req in headerMap));
    if (missingRequired.length > 0) {
      errors.push({ code: 'MISSING_REQUIRED_HEADERS', line: nonEmpty[0].line, message: `Missing required columns: ${missingRequired.join(', ')}.` });
      return { headers: rawHeaders, rows: [], errors, warnings };
    }
    const rows = nonEmpty.slice(1).map((rec) => {
      const obj = { _line: rec.line };
      for (const [canonical, idx] of Object.entries(headerMap)) obj[canonical] = idx < rec.cells.length ? rec.cells[idx] : '';
      if (rec.cells.length !== rawHeaders.length) {
        warnings.push({ code: 'COLUMN_COUNT_MISMATCH', line: rec.line, message: `Row has ${rec.cells.length} fields; expected ${rawHeaders.length}.` });
      }
      return obj;
    });
    return { headers: rawHeaders, rows, errors, warnings };
  }

  // ---------------------------------------------------------------------------
  // Vector Algebra, Plane/Pole Geometry & True Schmidt Projection
  // ---------------------------------------------------------------------------
  const deg2rad = (d) => (d * Math.PI) / 180;
  const rad2deg = (r) => ((r * 180) / Math.PI + 360) % 360;

  function isValidVector(v) {
    return Array.isArray(v) && v.length === 3 && v.every(Number.isFinite) && Math.hypot(v[0], v[1], v[2]) > 1e-9;
  }
  function tryNormVec(v) {
    if (!isValidVector(v)) return null;
    const m = Math.hypot(v[0], v[1], v[2]);
    return [v[0] / m, v[1] / m, v[2] / m];
  }
  function dot(a, b) { return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]; }
  function toLowerHemisphere(v) {
    const n = tryNormVec(v);
    return n ? (n[2] < 0 ? [-n[0], -n[1], -n[2]] : n) : null;
  }
  function trendPlungeToVector(trendDeg, plungeDeg) {
    const t = deg2rad(trendDeg), p = deg2rad(plungeDeg), cp = Math.cos(p);
    return tryNormVec([cp * Math.sin(t), cp * Math.cos(t), Math.sin(p)]);
  }
  function vectorToTrendPlunge(v) {
    const h = toLowerHemisphere(v);
    if (!h) return null;
    const plunge = (Math.asin(Math.max(-1, Math.min(1, h[2]))) * 180) / Math.PI;
    const trend = rad2deg(Math.atan2(h[0], h[1]));
    return {
      trend: Number(trend.toFixed(1)),
      plunge: Number(Math.abs(plunge).toFixed(1)),
      formatted: `${String(Math.round(trend % 360)).padStart(3, '0')}/${String(Math.round(Math.abs(plunge))).padStart(2, '0')}`
    };
  }
  function planePoleVector(strikeDeg, dipDeg, convention = 'rhr') {
    const dipDir = convention === 'dipdir' ? strikeDeg : (strikeDeg + 90) % 360;
    const dipRad = deg2rad(dipDeg), dirRad = deg2rad(dipDir), sinDip = Math.sin(dipRad);
    return toLowerHemisphere([sinDip * Math.sin(dirRad), sinDip * Math.cos(dirRad), Math.cos(dipRad)]);
  }
  function angleBetweenDeg(a, b, axial = true) {
    const va = tryNormVec(a), vb = tryNormVec(b);
    if (!va || !vb) return null;
    let d = dot(va, vb);
    if (axial) d = Math.abs(d);
    return (Math.acos(Math.max(-1, Math.min(1, d))) * 180) / Math.PI;
  }
  function schmidtProject(v) {
    const h = toLowerHemisphere(v);
    if (!h) return null;
    const r = Math.sqrt(Math.max(0, 1 - h[2]));
    const az = Math.atan2(h[0], h[1]);
    return { projection: 'schmidt_equal_area', x: r * Math.sin(az), y: -r * Math.cos(az) };
  }
  function haversineMeters(lat1, lon1, lat2, lon2) {
    const R = 6371000, dLat = deg2rad(lat2 - lat1), dLon = deg2rad(lon2 - lon1);
    const a = Math.sin(dLat / 2) ** 2 + Math.cos(deg2rad(lat1)) * Math.cos(deg2rad(lat2)) * Math.sin(dLon / 2) ** 2;
    return 2 * R * Math.asin(Math.min(1, Math.sqrt(a)));
  }

  // ---------------------------------------------------------------------------
  // Jacobi Eigendecomposition, Tensor, Fabric, Fisher & Bootstrap
  // ---------------------------------------------------------------------------
  function jacobiEigen3x3(mat, maxIterations = 100, tol = 1e-12) {
    const orig = mat.map((r) => r.slice());
    const traceInput = orig[0][0] + orig[1][1] + orig[2][2];
    const A = orig.map((r) => r.slice());
    const V = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
    let iterations = 0;
    let maxOffDiag = 0;

    for (let iter = 0; iter < maxIterations; iter++) {
      iterations = iter + 1;
      let p = 0, q = 1;
      maxOffDiag = Math.abs(A[0][1]);
      if (Math.abs(A[0][2]) > maxOffDiag) { p = 0; q = 2; maxOffDiag = Math.abs(A[0][2]); }
      if (Math.abs(A[1][2]) > maxOffDiag) { p = 1; q = 2; maxOffDiag = Math.abs(A[1][2]); }
      if (maxOffDiag < tol) break;

      const app = A[p][p], aqq = A[q][q], apq = A[p][q];
      const tau = (aqq - app) / (2 * apq);
      const t = tau >= 0 ? 1 / (tau + Math.sqrt(1 + tau * tau)) : -1 / (-tau + Math.sqrt(1 + tau * tau));
      const c = 1 / Math.sqrt(1 + t * t);
      const s = t * c;

      A[p][p] = app - t * apq;
      A[q][q] = aqq + t * apq;
      A[p][q] = 0;
      A[q][p] = 0;

      for (let r = 0; r < 3; r++) {
        if (r !== p && r !== q) {
          const arp = A[r][p], arq = A[r][q];
          A[r][p] = A[p][r] = c * arp - s * arq;
          A[r][q] = A[q][r] = s * arp + c * arq;
        }
        const vrp = V[r][p], vrq = V[r][q];
        V[r][p] = c * vrp - s * vrq;
        V[r][q] = s * vrp + c * vrq;
      }
    }

    const pairs = [0, 1, 2].map((i) => {
      const vec = [V[0][i], V[1][i], V[2][i]];
      return { value: A[i][i], rawValue: A[i][i], vector: tryNormVec(vec) || vec };
    });
    pairs.sort((a, b) => b.value - a.value);

    const values = pairs.map((p) => Math.max(0, p.value));
    const vectors = pairs.map((p) => toLowerHemisphere(p.vector) || p.vector);
    const traceOutput = values[0] + values[1] + values[2];

    let maxOrthoErr = 0;
    for (let i = 0; i < 3; i++) {
      for (let j = i; j < 3; j++) {
        const d = dot(vectors[i], vectors[j]);
        const err = i === j ? Math.abs(d - 1) : Math.abs(d);
        if (err > maxOrthoErr) maxOrthoErr = err;
      }
    }

    let maxReconErr = 0;
    for (let r = 0; r < 3; r++) {
      for (let cIdx = 0; cIdx < 3; cIdx++) {
        const recon =
          pairs[0].rawValue * vectors[0][r] * vectors[0][cIdx] +
          pairs[1].rawValue * vectors[1][r] * vectors[1][cIdx] +
          pairs[2].rawValue * vectors[2][r] * vectors[2][cIdx];
        const err = Math.abs(recon - orig[r][cIdx]);
        if (err > maxReconErr) maxReconErr = err;
      }
    }

    return {
      values,
      vectors,
      diagnostics: {
        converged: maxOffDiag < tol,
        iterations,
        maxOffDiagonal: Number(maxOffDiag.toExponential(2)),
        traceInput: Number(traceInput.toFixed(6)),
        traceOutput: Number(traceOutput.toFixed(6)),
        traceError: Number(Math.abs(traceInput - traceOutput).toExponential(2)),
        maxOrthogonalityError: Number(maxOrthoErr.toExponential(2)),
        reconstructionError: Number(maxReconErr.toExponential(2))
      }
    };
  }

  function sanitizeVectorBatch(vectors) {
    const valid = [], dropped = [];
    (vectors || []).forEach((v, index) => {
      const n = tryNormVec(v);
      if (n) valid.push(n);
      else dropped.push({ index, reason: 'Non-finite or near-zero vector' });
    });
    return { valid, dropped, invalidVectorCount: dropped.length };
  }

  function computeOrientationTensor(vectors, options = {}) {
    const threshold = Number.isFinite(Number(options.degeneracyThreshold)) ? Number(options.degeneracyThreshold) : 0.05;
    const { valid: clean, dropped, invalidVectorCount } = sanitizeVectorBatch(vectors);
    const n = clean.length;
    if (n === 0) {
      return { n: 0, invalidVectorCount, droppedVectors: dropped, tensor: null, eigenvalues: null, eigenvectors: null, eigenDiagnostics: null, degeneracy: { isDegenerate: true, degenerateV1: true, degenerateV2: true, degenerateV3: true }, woodcock: null, stability: 0 };
    }
    const T = [[0, 0, 0], [0, 0, 0], [0, 0, 0]];
    for (const u of clean) for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) T[i][j] += (u[i] * u[j]) / n;
    const eig = jacobiEigen3x3(T);
    const [s1, s2, s3] = eig.values;
    const gap12 = s1 - s2, gap23 = s2 - s3;
    const degenerateV1 = gap12 < threshold, degenerateV3 = gap23 < threshold, degenerateV2 = degenerateV1 && degenerateV3;
    const woodcockK = gap12 > 1e-6 && gap23 > 1e-6 ? Math.log(Math.max(1e-6, s1) / Math.max(1e-6, s2)) / Math.log(Math.max(1e-6, s2) / Math.max(1e-6, s3)) : null;
    const woodcockC = Math.log(Math.max(1e-6, s1) / Math.max(1e-6, s3));
    return {
      n, invalidVectorCount, droppedVectors: dropped, tensor: T,
      eigenvalues: { s1, s2, s3 },
      eigenvectors: { v1: eig.vectors[0], v2: eig.vectors[1], v3: eig.vectors[2] },
      eigenDiagnostics: eig.diagnostics,
      degeneracy: { threshold, gap12: Number(gap12.toFixed(4)), gap23: Number(gap23.toFixed(4)), degenerateV1, degenerateV2, degenerateV3, isDegenerate: degenerateV1 || degenerateV3 },
      woodcock: { k: woodcockK !== null && Number.isFinite(woodcockK) ? Number(woodcockK.toFixed(3)) : null, c: Number.isFinite(woodcockC) ? Number(woodcockC.toFixed(3)) : null },
      stability: Number(Math.max(0, Math.min(1, (s1 - s3) * Math.min(1, n / 15))).toFixed(3))
    };
  }

  function classifyFabric(tensorRes) {
    if (!tensorRes || tensorRes.n < 3 || !tensorRes.eigenvalues || !tensorRes.woodcock) {
      return {
        category: 'Random Distribution',
        subtype: 'Insufficient Sample',
        suitableForTensor: false,
        suitableForFoldAnalysis: false,
        suitableForBetaAxis: false,
        reason: 'Fewer than 3 valid non-zero measurements or missing tensor diagnostics.'
      };
    }

    const { s1, s2, s3 } = tensorRes.eigenvalues;
    const deg = tensorRes.degeneracy || {};
    const gap23 = Number.isFinite(Number(deg.gap23)) ? Number(deg.gap23) : (s2 - s3);
    const degenerateV3 = Boolean(deg.degenerateV3);
    const isDegenerate = Boolean(deg.isDegenerate);
    const gapThreshold = Number.isFinite(Number(deg.threshold)) ? Number(deg.threshold) : 0.05;

    const k = tensorRes.woodcock.k;
    const c = tensorRes.woodcock.c;

    const hasStrength = Number.isFinite(c) && c >= 0.8 && (s1 - s3) >= gapThreshold;
    const isPlanarGirdle = hasStrength && (k === null || !Number.isFinite(k)) && gap23 >= gapThreshold;

    let category = 'Random Distribution';
    let subtype = 'Weak / Isotropic';

    if (!hasStrength) {
      category = 'Random Distribution';
      subtype = (!Number.isFinite(c) || c < 0.8) ? 'Weak Concentration' : 'Low Anisotropy';
    } else if (isPlanarGirdle) {
      category = 'Girdle';
      subtype = 'Symmetric / Planar Girdle';
    } else if (k === null || !Number.isFinite(k)) {
      category = 'Random Distribution';
      subtype = 'Degenerate / Ambiguous';
    } else if (k >= 1.0) {
      category = 'Point Cluster';
      subtype = c >= 2.0 ? 'Strong Point Cluster' : 'Weak Point Cluster';
    } else {
      category = 'Girdle';
      subtype = c >= 2.0 ? 'Strong Girdle' : 'Weak Girdle';
    }

    const isGirdle = category === 'Girdle';
    const suitableForBetaAxis = isGirdle && tensorRes.n >= 5 && !degenerateV3;

    return {
      category,
      subtype,
      isDegenerate,
      suitableForTensor: true,
      suitableForFoldAnalysis: isGirdle && tensorRes.n >= 5,
      suitableForBetaAxis,
      reason: !isGirdle
        ? `${category} (${subtype}); girdle required for beta axis.`
        : tensorRes.n < 5
          ? `Girdle N=${tensorRes.n} (< 5).`
          : degenerateV3
            ? `Degenerate minor eigenvalues (gap23=${gap23}).`
            : 'Eligible for beta-axis (v3).',
      summary: `${subtype} (s1=${s1.toFixed(3)}, s2=${s2.toFixed(3)}, s3=${s3.toFixed(3)})`
    };
  }}

  function computeFisherStats(vectors, axial = false) {
    const { valid: clean, dropped, invalidVectorCount } = sanitizeVectorBatch(vectors);
    if (clean.length === 0) return null;
    let aligned = clean.slice();
    if (axial) {
      const seedTensor = computeOrientationTensor(clean);
      let axisRef = seedTensor?.eigenvectors?.v1 || clean[0];
      for (let pass = 0; pass < 2; pass++) {
        aligned = clean.map((v) => (dot(v, axisRef) < 0 ? [-v[0], -v[1], -v[2]] : v));
        const sum = aligned.reduce((a, v) => [a[0] + v[0], a[1] + v[1], a[2] + v[2]], [0, 0, 0]);
        axisRef = toLowerHemisphere(sum) || axisRef;
      }
    }
    const sum = aligned.reduce((a, v) => [a[0] + v[0], a[1] + v[1], a[2] + v[2]], [0, 0, 0]);
    const R = Math.hypot(sum[0], sum[1], sum[2]), n = clean.length, rBar = R / n;
    const sphericalVariance = Number((1 - rBar).toFixed(4));
    const meanDir = toLowerHemisphere(sum);

    let alpha95Deg = null;
    let confidenceConeType = 'not_applicable_axial_use_bootstrap_or_bingham';
    if (!axial) {
      if (n >= 3 && R > 0) {
        const cosArg = 1 - ((n - R) / R) * (Math.pow(20, 1 / (n - 1)) - 1);
        if (cosArg >= -1 && cosArg <= 1) {
          alpha95Deg = Number(((Math.acos(cosArg) * 180) / Math.PI).toFixed(1));
          confidenceConeType = 'fisher_alpha95_directional';
        } else {
          confidenceConeType = 'unbounded_dispersion';
        }
      } else {
        confidenceConeType = 'insufficient_sample';
      }
    }

    return {
      n, invalidVectorCount, droppedVectors: dropped,
      metricType: axial ? 'Axial Mean (Hemispherically Aligned)' : 'Directional Fisher Mean',
      resultantLength: Number(R.toFixed(3)),
      rBar: Number(rBar.toFixed(4)),
      sphericalVariance,
      confidenceConeType,
      fisherAssumptionsMet: !axial && rBar > 0.5 && n >= 3 && alpha95Deg !== null,
      assumptionNote: axial
        ? 'Axial data: Fisher alpha95 is suppressed (null); use bootstrap dispersion or Bingham statistics.'
        : alpha95Deg !== null && rBar > 0.5
          ? 'Directional unimodal concentration supports Fisher alpha95.'
          : 'Low concentration or small N; interpret directional mean cautiously.',
      alpha95Deg,
      meanVector: meanDir,
      meanOrientation: meanDir ? vectorToTrendPlunge(meanDir).formatted : null
    };
  }

  function runBootstrap(recordsOrVectors, options = {}) {
    const requestedIterations = Math.max(1000, Math.floor(Number(options.iterations) || 1000));
    const axial = options.axial !== false;
    const targetEigenvector = ['v1', 'v2', 'v3'].includes(options.targetEigenvector)
      ? options.targetEigenvector
      : (axial ? 'v3' : 'v1');
    const seed = safeDeriveSeed(recordsOrVectors, options.seed);
    const modePref = options.bootstrapMode || 'auto';
    const clusterThreshold = options.clusterThreshold ?? 1.2;
    const degeneracyThreshold = options.degeneracyThreshold ?? 0.05;
    const minValidRatio = options.minBootstrapValidRatio ?? 0.5;
    const includeUnreliable = Boolean(options.includeUnreliableBootstrap);

    const isRecordArray = Array.isArray(recordsOrVectors) && recordsOrVectors[0] && 'vector' in recordsOrVectors[0];
    const dropped = [], items = [];
    (recordsOrVectors || []).forEach((entry, idx) => {
      const nVec = tryNormVec(isRecordArray ? entry?.vector : entry);
      if (!nVec) { dropped.push({ index: idx, reason: 'Invalid/zero vector' }); return; }
      items.push({ station: isRecordArray ? entry.station || 'UNKNOWN' : `v_${idx}`, vector: nVec });
    });

    if (items.length < 3) {
      return {
        metricDefinition: '95th-percentile angular deviation from reference eigenvector (not a frequentist CI)',
        targetEigenvector, requestedIterations, evaluatedReplicates: 0, excludedReplicates: 0, seed, modeUsed: 'none',
        status: 'insufficient_data', reliable: false, angularDeviationP95Deg: null, rmsDeg: null
      };
    }

    const clustersMap = new Map();
    for (const item of items) {
      if (!clustersMap.has(item.station)) clustersMap.set(item.station, []);
      clustersMap.get(item.station).push(item.vector);
    }
    const clusters = Array.from(clustersMap.values());
    const meanRecordsPerStation = items.length / clusters.length;
    const useStation = clusters.length >= 3 && (modePref === 'station' || (modePref === 'auto' && meanRecordsPerStation > clusterThreshold));

    const allVectors = items.map((x) => x.vector);
    const baseTensor = computeOrientationTensor(allVectors, { degeneracyThreshold });
    const refAxis = baseTensor.eigenvectors[targetEigenvector];
    const baseUnstable =
      targetEigenvector === 'v3' ? baseTensor.degeneracy.degenerateV3
        : targetEigenvector === 'v1' ? baseTensor.degeneracy.degenerateV1
          : baseTensor.degeneracy.degenerateV2;

    const rng = createRng(seed);
    const angles = [];
    let excludedReplicates = 0;

    for (let b = 0; b < requestedIterations; b++) {
      const sample = [];
      if (useStation) {
        for (let c = 0; c < clusters.length; c++) {
          const picked = clusters[Math.floor(rng() * clusters.length)];
          for (const vec of picked) sample.push(vec);
        }
      } else {
        for (let k = 0; k < allVectors.length; k++) sample.push(allVectors[Math.floor(rng() * allVectors.length)]);
      }
      const t = computeOrientationTensor(sample, { degeneracyThreshold });
      const repDegenerate = !t || !t.eigenvectors || (
        targetEigenvector === 'v3' ? t.degeneracy.degenerateV3
          : targetEigenvector === 'v1' ? t.degeneracy.degenerateV1
            : t.degeneracy.degenerateV2
      );
      if (repDegenerate) { excludedReplicates += 1; continue; }
      const ang = angleBetweenDeg(refAxis, t.eigenvectors[targetEigenvector], true);
      if (ang !== null) angles.push(ang);
    }

    angles.sort((a, b) => a - b);
    const evaluatedReplicates = angles.length;
    const ratioOk = evaluatedReplicates >= Math.max(200, Math.floor(requestedIterations * minValidRatio));
    const reliable = !baseUnstable && ratioOk && evaluatedReplicates > 0;
    const rawP95 = evaluatedReplicates ? Number(angles[Math.min(evaluatedReplicates - 1, Math.floor(0.95 * evaluatedReplicates))].toFixed(1)) : null;
    const rawRms = evaluatedReplicates ? Number(Math.sqrt(angles.reduce((a, x) => a + x * x, 0) / evaluatedReplicates).toFixed(1)) : null;

    const out = {
      metricDefinition: '95th-percentile angular deviation from reference eigenvector (not a frequentist CI)',
      targetEigenvector, requestedIterations, evaluatedReplicates, excludedReplicates,
      clusterCoverageRatio: Number((evaluatedReplicates / requestedIterations).toFixed(3)),
      seed, modeUsed: useStation ? 'station_cluster' : 'record',
      stationCount: clusters.length,
      meanRecordsPerStation: Number(meanRecordsPerStation.toFixed(2)),
      status: evaluatedReplicates > 0 ? 'completed' : 'insufficient_data',
      reliable,
      instabilityReason: reliable ? null
        : baseUnstable ? `Base eigenvector ${targetEigenvector} is poorly separated (degenerate eigenvalues).`
          : `Only ${evaluatedReplicates}/${requestedIterations} replicates remained non-degenerate (${excludedReplicates} excluded).`,
      invalidVectorCount: dropped.length, droppedVectors: dropped,
      angularDeviationP95Deg: reliable ? rawP95 : null,
      rmsDeg: reliable ? rawRms : null
    };
    if (!reliable && includeUnreliable && rawP95 !== null) {
      out.diagnosticUnreliableDispersionDeg = rawP95;
      out.diagnosticUnreliableRmsDeg = rawRms;
    }
    return out;
  }

  function agreementRating(angleDeg) {
    if (angleDeg === null || !Number.isFinite(angleDeg)) return 'No Evidence';
    if (angleDeg <= 10) return 'Excellent';
    if (angleDeg <= 20) return 'Good';
    if (angleDeg <= 35) return 'Moderate';
    return 'Poor';
  }

  function agreementWeight(rating) {
    if (rating === 'Excellent') return 1.0;
    if (rating === 'Good') return 0.75;
    if (rating === 'Moderate') return 0.35;
    return 0;
  }

  function validateAndNormalizeRecords(rawRows, opts) {
    const records = [], validationErrors = [], warnings = [], mismatchAudit = [], stationNotices = [], stationConflicts = [];
    const stationRecords = new Map();
    const approvedSet = new Set(opts.approvedMismatchLines);
    let excludedSpatialCount = 0;

    (rawRows || []).forEach((row, idx) => {
      const line = Number.isFinite(Number(row?._line)) ? Number(row._line) : idx + 2;
      const station = String(row?.station || '').trim();
      const structRaw = String(row?.structure || '').trim().toUpperCase();
      const strikeRaw = String(row?.strike ?? '').trim();
      const dipRaw = String(row?.dip ?? '').trim();
      const genRaw = String(row?.generation || '').trim().toUpperCase();

      if (!station) { validationErrors.push({ line, code: 'MISSING_STATION', message: 'Missing Station.' }); return; }
      if (!(structRaw in STRUCTURE_META)) { validationErrors.push({ line, code: 'UNKNOWN_STRUCTURE', message: `Unknown structure "${row?.structure || ''}".` }); return; }
      if (strikeRaw === '' || !Number.isFinite(Number(strikeRaw)) || Number(strikeRaw) < 0 || Number(strikeRaw) > 360) {
        validationErrors.push({ line, code: 'INVALID_STRIKE', message: `Invalid/blank strike "${row?.strike ?? ''}".` }); return;
      }
      if (dipRaw === '' || !Number.isFinite(Number(dipRaw)) || Number(dipRaw) < 0 || Number(dipRaw) > 90) {
        validationErrors.push({ line, code: 'INVALID_DIP', message: `Invalid/blank dip "${row?.dip ?? ''}".` }); return;
      }

      const meta = STRUCTURE_META[structRaw];
      if (genRaw && !ALLOWED_GENERATIONS.has(genRaw)) {
        validationErrors.push({ line, code: 'INVALID_GENERATION', message: `Unrecognized generation "${genRaw}" (allowed: F1, F2, F3, S3).` });
        return;
      }

      const generation = genRaw || meta.defaultPhase;
      let hasMismatch = false, mismatchApproved = true;
      if (genRaw && genRaw !== meta.defaultPhase) {
        hasMismatch = true;
        mismatchApproved = approvedSet.has(line);
        const msg = `Line ${line} (Station ${station}): ${structRaw} expects ${meta.defaultPhase}, recorded ${genRaw} (${mismatchApproved ? 'approved' : 'pending approval'}).`;
        if (opts.mismatchPolicy === 'reject') { validationErrors.push({ line, code: 'GENERATION_STRUCTURE_MISMATCH', message: msg }); return; }
        warnings.push({ line, station, code: 'GENERATION_STRUCTURE_MISMATCH', approved: mismatchApproved, message: msg });
        mismatchAudit.push({ line, station, structure: structRaw, expectedPhase: meta.defaultPhase, recordedGeneration: genRaw, approved: mismatchApproved });
      }

      const latRaw = String(row?.latitude ?? '').trim(), lonRaw = String(row?.longitude ?? '').trim();
      const lat = latRaw === '' ? NaN : Number(latRaw), lon = lonRaw === '' ? NaN : Number(lonRaw);
      const spatialValid = Number.isFinite(lat) && Number.isFinite(lon) && lat >= -90 && lat <= 90 && lon >= -180 && lon <= 180;
      if (!spatialValid) {
        excludedSpatialCount += 1;
        warnings.push({ line, station, code: 'EXCLUDED_FROM_MAP', message: `Station "${station}" excluded from spatial map due to invalid/missing WGS84 coordinates.` });
      }

      const strike = Number(strikeRaw), dip = Number(dipRaw);
      const domain = String(row?.domain || 'UNASSIGNED').trim() || 'UNASSIGNED';
      const lithology = String(row?.lithology || 'UNSPECIFIED').trim() || 'UNSPECIFIED';
      const younging = String(row?.younging || '').trim();
      const vector = meta.kind === 'plane' ? planePoleVector(strike, dip, opts.convention) : trendPlungeToVector(strike, dip);
      if (!vector) { validationErrors.push({ line, code: 'INVALID_VECTOR', message: `Zero/degenerate vector at station "${station}".` }); return; }

      const rec = {
        id: `rec_${line}_${idx}`, line, station,
        latitude: spatialValid ? lat : null, longitude: spatialValid ? lon : null, spatialValid,
        structure: structRaw, kind: meta.kind, phase: generation, expectedPhase: meta.defaultPhase,
        hasMismatch, mismatchApproved, axial: meta.axial, generation, strike, dip, domain, lithology, younging,
        vector, projection: schmidtProject(vector)
      };
      records.push(rec);

      if (!stationRecords.has(station)) {
        stationRecords.set(station, [rec]);
      } else {
        const list = stationRecords.get(station), anchor = list[0], reasons = [];
        if (anchor.domain !== domain) reasons.push(`Domain mismatch ("${anchor.domain}" vs "${domain}")`);
        if (anchor.lithology !== lithology && lithology !== 'UNSPECIFIED' && anchor.lithology !== 'UNSPECIFIED') reasons.push(`Lithology mismatch ("${anchor.lithology}" vs "${lithology}")`);
        if (anchor.spatialValid && spatialValid) {
          const dist = haversineMeters(anchor.latitude, anchor.longitude, lat, lon);
          if (dist > opts.driftToleranceMeters) reasons.push(`Coordinate drift ${Math.round(dist)} m (> ${opts.driftToleranceMeters} m)`);
        }
        if (reasons.length > 0) stationConflicts.push({ station, anchorLine: anchor.line, conflictLine: line, reasons });
        list.push(rec);
      }
    });

    for (const [station, list] of stationRecords.entries()) {
      const structs = Array.from(new Set(list.map((r) => r.structure)));
      const gens = Array.from(new Set(list.map((r) => r.generation)));
      if (structs.length > 1 || gens.length > 1) {
        stationNotices.push({ station, recordCount: list.length, structures: structs, generations: gens, message: `Station "${station}" has ${list.length} records across ${structs.join(', ')} (${gens.join(', ')}).` });
      }
    }

    return { records, validationErrors, warnings, mismatchAudit, stationNotices, stationConflicts, excludedSpatialCount };
  }

  function runAnalysis(input, options = {}) {
    const stageLog = [];
    const recordStage = (name, status, summary, detail = null) => stageLog.push({ stage: stageLog.length + 1, name, status, summary, detail });
    let opts, seed;

    try {
      opts = normalizeOptions(options);
      seed = safeDeriveSeed(input, opts.bootstrapSeed);
    } catch (err) {
      recordStage('Import', 'failed', err.message);
      for (let i = 1; i < PIPELINE_STAGES.length; i++) recordStage(PIPELINE_STAGES[i], 'skipped', 'Halted before import.');
      return deepFreezeSafe({ engineVersion: ENGINE_VERSION, halted: true, haltReason: err.message, pipelineCounts: { passed: 0, warned: 0, skipped: PIPELINE_STAGES.length - 1, blocked: 0, failed: 1 }, stageLog });
    }

    const finalize = (payload) => {
      const pipelineCounts = stageLog.reduce((acc, s) => { acc[s.status] = (acc[s.status] || 0) + 1; return acc; }, { passed: 0, warned: 0, skipped: 0, blocked: 0, failed: 0 });
      const snap = { engineVersion: ENGINE_VERSION, generatedAt: new Date().toISOString(), projection: 'schmidt_equal_area', options: opts, pipelineCounts, stageLog, ...payload };
      snap.findingsReport = buildFindingsReport(snap);
      return opts.freezeSnapshot ? deepFreezeSafe(snap) : snap;
    };

    let parsed;
    try {
      parsed = typeof input === 'string' ? parseCsvRFC4180(input) : Array.isArray(input) ? normalizeObjectRows(input) : (() => { throw new Error('Expected CSV string or object array.'); })();
      if (parsed.errors.length > 0) {
        recordStage('Import', 'failed', parsed.errors[0].message, parsed.errors);
        for (let i = 1; i < PIPELINE_STAGES.length; i++) recordStage(PIPELINE_STAGES[i], 'skipped', 'Halted due to import error.');
        return finalize({ halted: true, haltReason: parsed.errors[0].message, validationErrors: parsed.errors, warnings: parsed.warnings, records: [] });
      }
      recordStage('Import', parsed.warnings.length > 0 ? 'warned' : 'passed', `Loaded ${parsed.rows.length} rows.`);
    } catch (err) {
      recordStage('Import', 'failed', err.message);
      for (let i = 1; i < PIPELINE_STAGES.length; i++) recordStage(PIPELINE_STAGES[i], 'skipped', 'Halted due to import exception.');
      return finalize({ halted: true, haltReason: err.message, records: [] });
    }

    let validated;
    try {
      validated = validateAndNormalizeRecords(parsed.rows, opts);
      const errCount = validated.validationErrors.length;
      if (errCount > opts.maxCorrectableErrors || validated.records.length === 0) {
        recordStage('Validation', 'failed', `Halted: ${errCount} error(s) (limit ${opts.maxCorrectableErrors}), ${validated.records.length} valid.`, validated.validationErrors);
        for (let i = 2; i < PIPELINE_STAGES.length; i++) recordStage(PIPELINE_STAGES[i], 'skipped', 'Halted due to validation threshold.');
        return finalize({ halted: true, haltReason: 'Validation threshold exceeded or zero valid records.', parsedHeaders: parsed.headers, validationErrors: validated.validationErrors, warnings: [...parsed.warnings, ...validated.warnings], mismatchAudit: validated.mismatchAudit, stationNotices: validated.stationNotices, stationConflicts: validated.stationConflicts, excludedSpatialCount: validated.excludedSpatialCount, records: validated.records });
      }
      recordStage('Validation', errCount > 0 || validated.warnings.length > 0 || validated.stationConflicts.length > 0 ? 'warned' : 'passed', `${validated.records.length} valid records, ${errCount} error(s), ${validated.mismatchAudit.length} mismatch(es).`);
    } catch (err) {
      recordStage('Validation', 'failed', err.message);
      for (let i = 2; i < PIPELINE_STAGES.length; i++) recordStage(PIPELINE_STAGES[i], 'skipped', 'Halted due to validation exception.');
      return finalize({ halted: true, haltReason: err.message, records: [] });
    }

    const domains = Array.from(new Set(validated.records.map((r) => r.domain)));
    const unknownDomain = opts.domainFilter !== 'ALL' && !domains.includes(opts.domainFilter);
    const effectiveRecords = unknownDomain ? [] : opts.domainFilter === 'ALL' ? validated.records : validated.records.filter((r) => r.domain === opts.domainFilter);
    const domainSelectionError = unknownDomain ? { code: 'UNKNOWN_DOMAIN', requestedDomain: opts.domainFilter, availableDomains: domains, message: `Domain "${opts.domainFilter}" not found. Select a valid domain or ALL.` } : null;

    recordStage('Geometry Routing', unknownDomain ? 'blocked' : effectiveRecords.length > 0 ? 'passed' : 'warned', unknownDomain ? 'Blocked: 0 records for requested domain.' : `Routed ${effectiveRecords.length} records.`);
    recordStage('Domain Partitioning', unknownDomain ? 'blocked' : 'passed', unknownDomain ? domainSelectionError.message : `Active domain: ${opts.domainFilter} (${domains.length} available).`);

    const unapprovedAll = validated.records.filter((r) => r.hasMismatch && !r.mismatchApproved);
    const approvalGate = { required: opts.requireMismatchApproval, unapprovedLines: unapprovedAll.map((r) => r.line), blocked: opts.requireMismatchApproval && unapprovedAll.length > 0 };

    const phases = {};
    let anyTensor = false, anyBeta = false, anyBootstrap = false, anyFoldComp = false, anyLineationComp = false, anyPhaseBlocked = false, anyReliableBootstrap = false;
    let bestApprovedFoldWeight = 0, bestApprovedLineWeight = 0;

    for (const [phaseKey, spec] of Object.entries(PHASE_MAP)) {
      const phaseRows = effectiveRecords.filter((r) => r.generation === phaseKey);
      const unapprovedRows = phaseRows.filter((r) => r.hasMismatch && !r.mismatchApproved);
      const phaseBlocked = opts.requireMismatchApproval && unapprovedRows.length > 0;
      if (phaseBlocked) anyPhaseBlocked = true;

      const reportingTier = phaseBlocked ? 'provisional_pending_approval' : 'approved';
      const planes = phaseRows.filter((r) => r.kind === 'plane');
      const axes = phaseRows.filter((r) => r.kind === 'fold_axis');
      const lineations = phaseRows.filter((r) => r.kind === 'lineation');

      const tensor = planes.length >= 3 ? computeOrientationTensor(planes.map((p) => p.vector), { degeneracyThreshold: opts.degeneracyThreshold }) : null;
      const fabric = classifyFabric(tensor);
      if (tensor && tensor.n >= 3) anyTensor = true;

      let betaAxis = { status: 'Not Calculated', reportingTier, reason: fabric.reason };
      let bootstrap = null;
      if (fabric.suitableForBetaAxis && tensor && isValidVector(tensor.eigenvectors?.v3)) {
        const betaVec = tensor.eigenvectors.v3;
        betaAxis = { status: 'Calculated', reportingTier, ...vectorToTrendPlunge(betaVec), vector: betaVec };
        bootstrap = {
          ...runBootstrap(planes, {
            iterations: opts.bootstrapIterations, axial: true, targetEigenvector: 'v3', seed: seed + phaseKey.charCodeAt(1),
            bootstrapMode: opts.bootstrapMode, clusterThreshold: opts.clusterThreshold,
            degeneracyThreshold: opts.degeneracyThreshold, minBootstrapValidRatio: opts.minBootstrapValidRatio,
            includeUnreliableBootstrap: opts.includeUnreliableBootstrap
          }),
          reportingTier
        };
        anyBeta = true;
        if (bootstrap.status === 'completed') anyBootstrap = true;
        if (bootstrap.reliable && !phaseBlocked) anyReliableBootstrap = true;
      }

      const fisherPlanes = planes.length ? { ...computeFisherStats(planes.map((p) => p.vector), true), reportingTier } : null;
      const fisherAxes = axes.length ? { ...computeFisherStats(axes.map((a) => a.vector), true), reportingTier } : null;
      const fisherLines = lineations.length ? { ...computeFisherStats(lineations.map((l) => l.vector), false), reportingTier } : null;

      let foldDiff = null, foldRating = 'No Evidence';
      if (axes.length > 0 && fisherAxes && betaAxis.vector) {
        const d = angleBetweenDeg(betaAxis.vector, fisherAxes.meanVector, true);
        if (d !== null) {
          foldDiff = Number(d.toFixed(1));
          foldRating = agreementRating(d);
          anyFoldComp = true;
          if (!phaseBlocked) bestApprovedFoldWeight = Math.max(bestApprovedFoldWeight, agreementWeight(foldRating));
        }
      }
      let lineDiff = null, lineRating = 'No Evidence';
      if (lineations.length > 0 && fisherLines && betaAxis.vector) {
        const d = angleBetweenDeg(betaAxis.vector, fisherLines.meanVector, false);
        if (d !== null) {
          lineDiff = Number(d.toFixed(1));
          lineRating = agreementRating(d);
          anyLineationComp = true;
          if (!phaseBlocked) bestApprovedLineWeight = Math.max(bestApprovedLineWeight, agreementWeight(lineRating));
        }
      }

      const isCorroborated = !phaseBlocked && betaAxis.status === 'Calculated' && (foldRating === 'Excellent' || foldRating === 'Good');
      phases[phaseKey] = {
        phase: phaseKey, spec, reportingTier,
        polyphaseContext: spec.refoldingNote,
        counts: { total: phaseRows.length, planes: planes.length, foldAxes: axes.length, lineations: lineations.length },
        approval: { required: opts.requireMismatchApproval, unapprovedLines: unapprovedRows.map((r) => r.line), status: phaseBlocked ? 'pending_mismatch_approval' : 'approved_or_clean' },
        tensor: tensor ? { ...tensor, reportingTier } : null,
        fabric: { ...fabric, reportingTier },
        betaAxis, bootstrap,
        fisher: { planes: fisherPlanes, foldAxes: fisherAxes, lineations: fisherLines },
        comparison: { reportingTier, measuredFoldAxis: fisherAxes?.meanOrientation || null, foldAxisDiffDeg: foldDiff, foldAxisRating: foldRating, measuredLineation: fisherLines?.meanOrientation || null, lineationDiffDeg: lineDiff, lineationRating: lineRating },
        interpretationStatus: phaseBlocked
          ? 'pending_mismatch_approval'
          : betaAxis.status === 'Calculated'
            ? (isCorroborated ? 'corroborated' : foldDiff !== null ? 'divergent_or_moderate_agreement' : 'provisional_beta_only')
            : 'blocked_or_incomplete',
        interpretation: phaseBlocked
          ? `${phaseKey}: Formal interpretation withheld pending approval for mismatch line(s) ${unapprovedRows.map((r) => r.line).join(', ')}.`
          : betaAxis.status === 'Calculated'
            ? `${phaseKey}: ${fabric.subtype}, beta axis ${betaAxis.formatted}, hinge agreement ${foldRating}.`
            : `${phaseKey}: Beta axis not calculated (${fabric.reason}).`
      };
    }

    const s3Rows = effectiveRecords.filter((r) => r.generation === 'S3');
    const s3Summary = { count: s3Rows.length, fisher: s3Rows.length ? computeFisherStats(s3Rows.map((r) => r.vector), true) : null, note: 'S3 isolated as later planar fabric; never merged into F1-F3.' };

    recordStage('Phase Partitioning', unknownDomain ? 'blocked' : effectiveRecords.length ? 'passed' : 'skipped', 'Partitioned by allowed Generation.');
    recordStage('Tensor Analysis', anyTensor ? 'passed' : 'skipped', anyTensor ? 'Tensors computed.' : 'No phase met N >= 3.');
    recordStage('Eigenvalue Analysis', anyTensor ? 'passed' : 'skipped', anyTensor ? 'Jacobi eigendecomposition done.' : 'Skipped.');
    recordStage('Woodcock Analysis', anyTensor ? 'passed' : 'skipped', anyTensor ? 'Woodcock K/C done.' : 'Skipped.');
    recordStage('Fabric Classification', anyTensor ? 'passed' : 'skipped', anyTensor ? 'Fabrics classified.' : 'Skipped.');
    recordStage('Suitability Filter', approvalGate.blocked ? 'blocked' : anyBeta ? 'passed' : 'warned', approvalGate.blocked ? 'Unapproved mismatch(es) flagged across dataset.' : anyBeta ? 'Suitability passed.' : 'No phase eligible for beta axis.');
    recordStage('Processor Selection', 'passed', `bootstrap=${opts.bootstrapMode}, freeze=${opts.freezeSnapshot}.`);
    recordStage('Beta-axis Calculation', anyBeta ? 'passed' : 'skipped', anyBeta ? 'Beta axes computed.' : 'Suppressed.');
    recordStage('Bootstrap', anyBootstrap ? 'passed' : 'skipped', anyBootstrap ? 'Bootstrap complete.' : 'No eligible phase.');
    recordStage('Fisher Statistics', effectiveRecords.length ? 'passed' : 'skipped', 'Fisher/axial stats done.');
    recordStage('Measured Fold Axis Comparison', anyFoldComp ? 'passed' : 'skipped', anyFoldComp ? 'Fold-axis comparisons done.' : 'No evidence.');
    recordStage('Measured Lineation Comparison', anyLineationComp ? 'passed' : 'skipped', anyLineationComp ? 'Lineation comparisons done.' : 'No evidence.');
    recordStage('Evidence Matrix', unknownDomain ? 'blocked' : 'passed', 'Matrix assembled.');

    const activeStations = new Set(effectiveRecords.map((r) => r.station)).size;
    const activeConflicts = validated.stationConflicts.filter((c) => effectiveRecords.some((r) => r.station === c.station));
    const activeExcluded = effectiveRecords.filter((r) => !r.spatialValid).length;
    const activeMismatches = effectiveRecords.filter((r) => r.hasMismatch);
    const activeUnapproved = activeMismatches.filter((r) => !r.mismatchApproved).length;

    const approvedTensors = Object.values(phases).filter((p) => p.reportingTier === 'approved' && p.tensor && p.tensor.n >= 3);
    const tensorFactor = approvedTensors.length
      ? (approvedTensors.reduce((a, p) => a + p.tensor.stability * (p.tensor.degeneracy.isDegenerate ? 0.5 : 1), 0) / approvedTensors.length) * 20
      : 0;
    const uncertaintyFactor = anyReliableBootstrap ? 10 : 0;
    const samplingFactor = Math.min(20, (activeStations / 15) * 20);
    const domainFactor = !unknownDomain && domains.length >= 2 ? 15 : 0;
    const agreementFactor = bestApprovedFoldWeight * 18 + bestApprovedLineWeight * 12;
    const penalty = Math.min(45, activeConflicts.length * 5 + activeExcluded * 2 + activeUnapproved * 6 + (activeMismatches.length - activeUnapproved) * 2);
    const score = unknownDomain ? 0 : Number(Math.max(0, Math.min(MAX_QUALITY_SCORE, tensorFactor + uncertaintyFactor + samplingFactor + domainFactor + agreementFactor - penalty)).toFixed(1));

    const qualityAssessment = {
      metricLabel: 'Analytical Quality Score (Non-Probabilistic Heuristic; Not a Confidence Interval)',
      scope: unknownDomain ? 'blocked' : opts.domainFilter,
      score, maxAllowed: MAX_QUALITY_SCORE,
      factors: {
        tensorStability: Number(tensorFactor.toFixed(1)),
        bootstrapReliability: Number(uncertaintyFactor.toFixed(1)),
        samplingDensity: Number(samplingFactor.toFixed(1)),
        domainCoverage: Number(domainFactor.toFixed(1)),
        evidenceAgreement: Number(agreementFactor.toFixed(1)),
        conflictPenalty: Number((-penalty).toFixed(1))
      }
    };
    recordStage('Confidence Assessment', unknownDomain ? 'blocked' : 'passed', `Analytical Quality Score: ${score}%.`);

    const recommendations = [];
    if (unknownDomain) recommendations.push(`Select one of the available domains (${domains.join(', ') || 'none'}) or ALL.`);
    if (approvalGate.blocked) recommendations.push(`Approve or correct mismatch line(s): ${approvalGate.unapprovedLines.join(', ')}.`);
    if (!effectiveRecords.some((r) => r.kind === 'lineation')) recommendations.push('Measure lineations (L1-L3).');
    if (!effectiveRecords.some((r) => r.kind === 'fold_axis')) recommendations.push('Measure hinge orientations (FA1-FA3).');
    recordStage('Recommendations Engine', 'passed', `${recommendations.length} recommendation(s).`);

    const limitations = [];
    if (unknownDomain) limitations.push('Requested domain not found; analysis blocked.');
    if (approvalGate.blocked) limitations.push('Report-grade conclusions withheld due to unapproved mismatches.');
    if (activeExcluded > 0) limitations.push(`${activeExcluded} selected record(s) excluded from spatial map.`);
    if (activeConflicts.length > 0) limitations.push(`${activeConflicts.length} station conflict(s) in active selection.`);
    recordStage('Limitations Engine', limitations.length ? 'warned' : 'passed', `${limitations.length} limitation(s).`);

    const interpretations = unknownDomain ? [domainSelectionError.message] : Object.values(phases).map((p) => p.interpretation);
    const activeGens = ['F1', 'F2', 'F3'].filter((k) => phases[k].counts.total > 0);
    if (s3Summary.count > 0) activeGens.push('S3');
    const regionalEvolution = unknownDomain ? 'Blocked due to invalid domain selection.' : activeGens.length ? `Observed sequence: ${activeGens.join(' -> ')}.` : 'No active generation evidence.';

    recordStage('Geological Interpretation', unknownDomain || anyPhaseBlocked ? 'blocked' : 'passed', 'Phase interpretations compiled.');
    recordStage('Regional Structural Evolution', unknownDomain ? 'blocked' : 'passed', regionalEvolution);
    recordStage('Render Report', 'passed', 'Snapshot ready.');

    return finalize({
      halted: false,
      domainStatus: unknownDomain ? 'blocked' : 'ok',
      domainSelectionError,
      activeDomain: unknownDomain ? null : opts.domainFilter,
      availableDomains: domains,
      approvalGate,
      parsedHeaders: parsed.headers,
      validationErrors: validated.validationErrors,
      warnings: [...parsed.warnings, ...validated.warnings],
      mismatchAudit: validated.mismatchAudit,
      stationNotices: validated.stationNotices,
      stationConflicts: validated.stationConflicts,
      excludedSpatialCount: validated.excludedSpatialCount,
      recordCount: effectiveRecords.length,
      spatialValidCount: effectiveRecords.filter((r) => r.spatialValid).length,
      records: effectiveRecords,
      phases,
      s3Summary,
      qualityAssessment,
      recommendations,
      limitations,
      interpretations,
      regionalEvolution
    });
  }
regionalEvolution
    });
  }

  function buildFindingsReport(snapshot) {
    if (!snapshot || snapshot.halted) {
      return {
        title: 'Structural Analysis Findings Report (Halted)',
        status: 'halted',
        summary: snapshot && snapshot.haltReason ? snapshot.haltReason : 'Analysis did not complete.',
        generationSummaries: [],
        interferenceAssessment: { status: 'unavailable', pattern: 'Not Evaluated', basis: 'Pipeline halted before phase partitioning.' },
        findings: [],
        limitations: [snapshot && snapshot.haltReason ? snapshot.haltReason : 'Input failed validation.'],
        recommendations: ['Fix CSV/schema or validation errors and re-run analysis.'],
        markdown: '# Structural Analysis Findings Report\n\nStatus: Halted.'
      };
    }

    if (snapshot.domainStatus === 'blocked') {
      return {
        title: 'Structural Analysis Findings Report (Domain Blocked)',
        status: 'blocked',
        summary: snapshot.domainSelectionError ? snapshot.domainSelectionError.message : 'Domain blocked.',
        generationSummaries: [],
        interferenceAssessment: { status: 'blocked', pattern: 'Not Evaluated', basis: 'Domain filter returned zero records; no silent widening to ALL.' },
        findings: [],
        limitations: ['Requested domain is absent from the dataset; no fold parameters were calculated.'],
        recommendations: [`Select an available domain (${(snapshot.availableDomains || []).join(', ') || 'none'}) or ALL.`],
        markdown: '# Structural Analysis Findings Report\n\nStatus: Domain Blocked.'
      };
    }

    const phases = snapshot.phases || {};
    const generationSummaries = [];
    const findings = [];
    const limitations = [...(snapshot.limitations || [])];
    const recommendations = [...(snapshot.recommendations || [])];

    for (const key of ['F1', 'F2', 'F3']) {
      const p = phases[key];
      if (!p) continue;
      const tensor = p.tensor;
      const eig = tensor && tensor.eigenvalues ? tensor.eigenvalues : null;
      const planeFisher = p.fisher && p.fisher.planes ? p.fisher.planes : null;
      const axisFisher = p.fisher && p.fisher.foldAxes ? p.fisher.foldAxes : null;
      const lineFisher = p.fisher && p.fisher.lineations ? p.fisher.lineations : null;
      const boot = p.bootstrap || null;
      const comp = p.comparison || {};
      const isApproved = p.reportingTier === 'approved';

      const summary = {
        generation: key,
        reportingTier: p.reportingTier,
        polyphaseContext: p.polyphaseContext || '',
        counts: p.counts,
        fabricCategory: p.fabric ? p.fabric.category : 'N/A',
        fabricSubtype: p.fabric ? p.fabric.subtype : 'N/A',
        woodcock: tensor && tensor.woodcock ? tensor.woodcock : null,
        eigenvalues: eig ? { s1: Number(eig.s1.toFixed(3)), s2: Number(eig.s2.toFixed(3)), s3: Number(eig.s3.toFixed(3)) } : null,
        degeneracy: tensor ? tensor.degeneracy : null,
        poleMaximaOrMean: planeFisher ? planeFisher.meanOrientation : null,
        planeRBar: planeFisher ? planeFisher.rBar : null,
        betaAxis: p.betaAxis && p.betaAxis.status === 'Calculated' ? p.betaAxis.formatted : 'Not Calculated',
        betaVector: p.betaAxis && p.betaAxis.vector ? p.betaAxis.vector : null,
        bootstrap: boot ? {
          reliable: boot.reliable,
          modeUsed: boot.modeUsed,
          evaluatedReplicates: boot.evaluatedReplicates,
          excludedReplicates: boot.excludedReplicates,
          angularDeviationP95Deg: boot.angularDeviationP95Deg,
          rmsDeg: boot.rmsDeg,
          instabilityReason: boot.instabilityReason
        } : null,
        measuredFoldAxis: comp.measuredFoldAxis || (axisFisher ? axisFisher.meanOrientation : null),
        foldAxisDiffDeg: comp.foldAxisDiffDeg,
        foldAxisRating: comp.foldAxisRating || 'No Evidence',
        measuredLineation: comp.measuredLineation || (lineFisher ? lineFisher.meanOrientation : null),
        lineationDiffDeg: comp.lineationDiffDeg,
        lineationRating: comp.lineationRating || 'No Evidence',
        interpretationStatus: p.interpretationStatus,
        interpretation: p.interpretation
      };
      generationSummaries.push(summary);

      if (p.counts.total > 0) {
        if (!isApproved) {
          findings.push(`${key} [PROVISIONAL — APPROVAL PENDING]: ${p.counts.total} record(s) include unapproved mismatch line(s) ${p.approval.unapprovedLines.join(', ')}; excluded from formal conclusions.`);
        } else if (p.betaAxis && p.betaAxis.status === 'Calculated') {
          const bootText = boot && boot.reliable && boot.angularDeviationP95Deg != null
            ? `bootstrap P95 ${boot.angularDeviationP95Deg}° (${boot.modeUsed}, ${boot.evaluatedReplicates}/${boot.requestedIterations} valid)`
            : 'bootstrap dispersion withheld/unreliable';
          const hingeText = comp.foldAxisDiffDeg != null
            ? `vs. measured FA ${comp.measuredFoldAxis} (Δ ${comp.foldAxisDiffDeg}°, ${comp.foldAxisRating})`
            : 'no measured FA comparison';
          findings.push(`${key}: ${summary.fabricSubtype} (${summary.fabricCategory}, Woodcock K=${summary.woodcock?.k ?? 'n/a'}, C=${summary.woodcock?.c ?? 'n/a'}); β-axis ${summary.betaAxis}, ${bootText}, ${hingeText}.`);
        } else {
          findings.push(`${key}: ${summary.fabricCategory} (${summary.fabricSubtype}, N_planes=${p.counts.planes}); β-axis not calculated (${p.betaAxis ? p.betaAxis.reason : 'insufficient girdle'}).`);
        }
      }
    }

    if (snapshot.s3Summary && snapshot.s3Summary.count > 0) {
      const s3Fisher = snapshot.s3Summary.fisher;
      generationSummaries.push({
        generation: 'S3',
        reportingTier: snapshot.approvalGate && snapshot.approvalGate.blocked ? 'provisional_pending_approval' : 'approved',
        polyphaseContext: snapshot.s3Summary.note,
        counts: { total: snapshot.s3Summary.count, planes: snapshot.s3Summary.count, foldAxes: 0, lineations: 0 },
        fabricCategory: 'Later Planar Fabric (Isolated)',
        fabricSubtype: 'Post-F3 / Cleavage-Crenulation Plane',
        woodcock: null, eigenvalues: null, degeneracy: null,
        poleMaximaOrMean: s3Fisher ? s3Fisher.meanOrientation : null,
        planeRBar: s3Fisher ? s3Fisher.rBar : null,
        betaAxis: 'Not Applicable (S3)', betaVector: null, bootstrap: null,
        measuredFoldAxis: null, foldAxisDiffDeg: null, foldAxisRating: 'No Evidence',
        measuredLineation: null, lineationDiffDeg: null, lineationRating: 'No Evidence',
        interpretationStatus: 'isolated_fabric',
        interpretation: snapshot.s3Summary.note
      });
      findings.push(`S3: ${snapshot.s3Summary.count} planar record(s) isolated from F1–F3; mean pole ${s3Fisher ? s3Fisher.meanOrientation : 'n/a'}.`);
    }

    const approvedBetas = generationSummaries.filter((g) => g.reportingTier === 'approved' && Array.isArray(g.betaVector));
    let interferenceAssessment;
    if (approvedBetas.length >= 2) {
      const pairs = [];
      for (let i = 0; i < approvedBetas.length; i++) {
        for (let j = i + 1; j < approvedBetas.length; j++) {
          const ang = angleBetweenDeg(approvedBetas[i].betaVector, approvedBetas[j].betaVector, true);
          if (ang !== null) pairs.push({ pair: `${approvedBetas[i].generation}-${approvedBetas[j].generation}`, angleDeg: Number(ang.toFixed(1)) });
        }
      }
      const maxAng = Math.max(...pairs.map((x) => x.angleDeg));
      const minAng = Math.min(...pairs.map((x) => x.angleDeg));
      let pattern = 'Oblique / Convergent Superposition (Heuristic)';
      if (maxAng <= 20) pattern = 'Coaxial / Near-Coaxial Refolding (Heuristic)';
      else if (minAng >= 70) pattern = 'Near-Orthogonal Superposition (Dome-Basin / Crescentic Candidate — Verify Outcrop Closure)';
      interferenceAssessment = {
        status: 'inferred_heuristic',
        pattern,
        pairs,
        basis: 'Computed strictly from inter-angle between approved phase β-axes (v3); outcrop closure and facing criteria are still required to confirm Ramsay classes.'
      };
      findings.push(`Interference (${pattern}): ${pairs.map((x) => `${x.pair} = ${x.angleDeg}°`).join(', ')}.`);
    } else {
      interferenceAssessment = {
        status: 'single_or_unapproved_phase',
        pattern: 'Insufficient Approved Multi-Phase Axes',
        pairs: [],
        basis: 'At least two approved phases with calculated β-axes are required to test axis-angle interference.'
      };
    }

    const uniqueLimitations = Array.from(new Set(limitations));
    const uniqueRecommendations = Array.from(new Set(recommendations));
    const mdLines = [
      `# Structural Analysis Findings Report (v${snapshot.engineVersion})`,
      `- Active Domain: **${snapshot.activeDomain || 'Blocked'}** | Quality Score (Non-Probabilistic, Cap 95): **${snapshot.qualityAssessment?.score ?? 'N/A'}%**`,
      `- Interference Assessment: **${interferenceAssessment.pattern}** (${interferenceAssessment.basis})`,
      '',
      '## Key Findings',
      ...(findings.length ? findings.map((f) => `- ${f}`) : ['- No active generation findings.']),
      '',
      '## Generation Summary',
      '| Gen | Tier | Fabric | Beta Axis | Pole Mean | FA Diff | Bootstrap P95 |',
      '| --- | --- | --- | --- | --- | --- | --- |',
      ...generationSummaries.map((g) => `| ${g.generation} | ${g.reportingTier} | ${g.fabricSubtype} | ${g.betaAxis} | ${g.poleMaximaOrMean || '—'} | ${g.foldAxisDiffDeg != null ? `${g.foldAxisDiffDeg}° (${g.foldAxisRating})` : '—'} | ${g.bootstrap && g.bootstrap.angularDeviationP95Deg != null ? `${g.bootstrap.angularDeviationP95Deg}°` : '—'} |`),
      '',
      '## Limitations',
      ...(uniqueLimitations.length ? uniqueLimitations.map((l) => `- ${l}`) : ['- None flagged.']),
      '',
      '## Recommendations',
      ...(uniqueRecommendations.length ? uniqueRecommendations.map((r) => `- ${r}`) : ['- None.'])
    ];

    return {
      title: `Structural Analysis Findings Report — Domain ${snapshot.activeDomain || 'Blocked'}`,
      status: snapshot.approvalGate && snapshot.approvalGate.blocked ? 'provisional' : 'complete',
      summary: snapshot.regionalEvolution || '',
      generationSummaries,
      interferenceAssessment,
      findings,
      limitations: uniqueLimitations,
      recommendations: uniqueRecommendations,
      markdown: mdLines.join('\n')
    };
  }

  return {
    ENGINE_VERSION, PIPELINE_STAGES, PHASE_MAP, STRUCTURE_META, ALLOWED_GENERATIONS,
    parseCsvRFC4180, normalizeObjectRows, validateAndNormalizeRecords, schmidtProject,
    planePoleVector, trendPlungeToVector, vectorToTrendPlunge, angleBetweenDeg,
    jacobiEigen3x3, computeOrientationTensor, classifyFabric, computeFisherStats, runBootstrap,
    buildFindingsReport, runAnalysis, deepFreezeSafe
  };
});
