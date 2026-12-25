/* structural-analysis.js — Standalone UMD Structural Geology Engine (v1.0.0) */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory();
  } else {
    root.GeoStructAnalysis = factory();
  }
})(typeof globalThis !== 'undefined' ? globalThis : this, function () {
  'use strict';

  const ENGINE_VERSION = '1.0.0';
  const MAX_QUALITY_SCORE = 95;

  const PIPELINE_STAGES = [
    'Import',
    'Validation',
    'Geometry Routing',
    'Domain Partitioning',
    'Phase Partitioning',
    'Tensor Analysis',
    'Eigenvalue Analysis',
    'Woodcock Analysis',
    'Fabric Classification',
    'Suitability Filter',
    'Processor Selection',
    'Beta-axis Calculation',
    'Bootstrap',
    'Fisher Statistics',
    'Measured Fold Axis Comparison',
    'Measured Lineation Comparison',
    'Evidence Matrix',
    'Confidence Assessment',
    'Recommendations Engine',
    'Limitations Engine',
    'Geological Interpretation',
    'Regional Structural Evolution',
    'Render Report'
  ];

  const PHASE_MAP = {
    F1: { label: 'Phase F1 (Early)', refoldingNote: 'Early folding phase; check S0/S1 transposition.' },
    F2: { label: 'Phase F2 (Intermediate)', refoldingNote: 'Intermediate folding phase; evaluate coaxial vs. oblique superposition.' },
    F3: { label: 'Phase F3 (Late)', refoldingNote: 'Late folding phase; verify cross-cutting cleavage/hinges.' }
  };

  const STRUCTURE_META = {
    S0: { kind: 'plane', generation: 'F1', convention: 'plane' },
    S1: { kind: 'plane', generation: 'F1', convention: 'plane' },
    S2: { kind: 'plane', generation: 'F2', convention: 'plane' },
    S3: { kind: 'plane', generation: 'S3', convention: 'plane' },
    L1: { kind: 'lineation', generation: 'F1', convention: 'line' },
    L2: { kind: 'lineation', generation: 'F2', convention: 'line' },
    L3: { kind: 'lineation', generation: 'F3', convention: 'line' },
    FA1: { kind: 'fold_axis', generation: 'F1', convention: 'axis' },
    FA2: { kind: 'fold_axis', generation: 'F2', convention: 'axis' },
    FA3: { kind: 'fold_axis', generation: 'F3', convention: 'axis' }
  };

  const ALLOWED_GENERATIONS = new Set(['F1', 'F2', 'F3', 'S3']);

  const DEFAULT_FABRIC_THRESHOLDS = {
    minStrengthC: 0.8,
    strongClusterC: 2.0,
    minEigenSpread: 0.05,
    degeneracyGap: 0.05,
    pointClusterK: 1.0
  };

  const HEADER_ALIASES = {
    station: 'station', station_id: 'station', id: 'station',
    latitude: 'latitude', lat: 'latitude', y: 'latitude',
    longitude: 'longitude', lon: 'longitude', lng: 'longitude', x: 'longitude',
    structure: 'structure', type: 'structure', fabric: 'structure',
    strike: 'strike', azimuth: 'strike', az: 'strike', dip_dir: 'strike', dipdir: 'strike',
    dip: 'dip', plunge: 'dip', inclination: 'dip',
    generation: 'generation', phase: 'generation', gen: 'generation',
    domain: 'domain', sector: 'domain', subdomain: 'domain',
    lithology: 'lithology', rock: 'lithology',
    younging: 'younging', facing: 'younging', way_up: 'younging'
  };

  function deepFreezeSafe(obj, seen = new WeakSet()) {
    if (!obj || typeof obj !== 'object') return obj;
    if (seen.has(obj)) return obj;
    seen.add(obj);
    if (Array.isArray(obj)) {
      for (let i = 0; i < obj.length; i++) deepFreezeSafe(obj[i], seen);
      return Object.freeze(obj);
    }
    for (const key of Object.keys(obj)) deepFreezeSafe(obj[key], seen);
    return Object.freeze(obj);
  }

  function isValidVector(v) {
    return Array.isArray(v) && v.length === 3 && v.every((n) => typeof n === 'number' && Number.isFinite(n));
  }

  function normalizeVec(v) {
    if (!isValidVector(v)) return null;
    const len = Math.hypot(v[0], v[1], v[2]);
    if (!Number.isFinite(len) || len === 0) return null;
    return [v[0] / len, v[1] / len, v[2] / len];
  }

  function dot(a, b) {
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
  }

  function toLowerHemisphere(v) {
    const n = normalizeVec(v);
    if (!n) return null;
    return n[2] < 0 ? [-n[0], -n[1], -n[2]] : n;
  }

  function normalizeHeaderKey(raw) {
    const k = String(raw || '').trim().toLowerCase().replace(/[\s-]+/g, '_');
    return HEADER_ALIASES[k] || k;
  }

  function parseCsvRFC4180(text) {
    const errors = [];
    const warnings = [];
    if (typeof text !== 'string' || text.trim() === '') {
      return { headers: [], rows: [], errors: [{ code: 'EMPTY_CSV', message: 'CSV input is empty.' }], warnings };
    }

    const src = text.charCodeAt(0) === 0xFEFF ? text.slice(1) : text;
    const table = [];
    let row = [];
    let field = '';
    let inQuotes = false;
    let quotedField = false;
    let line = 1;
    let fieldStartLine = 1;

    const pushField = () => {
      row.push({ value: field, quoted: quotedField, line: fieldStartLine });
      field = '';
      quotedField = false;
    };

    for (let i = 0; i < src.length; i++) {
      const ch = src[i];
      const next = src[i + 1];

      if (inQuotes) {
        if (ch === '"') {
          if (next === '"') {
            field += '"';
            i++;
          } else {
            inQuotes = false;
          }
        } else {
          if (ch === '\n') line++;
          field += ch;
        }
      } else {
        if (ch === '"' && field.length === 0 && !quotedField) {
          inQuotes = true;
          quotedField = true;
          fieldStartLine = line;
        } else if (ch === '"') {
          errors.push({
            code: 'INVALID_TRAILING_QUOTE_CHARS',
            line,
            message: `Line ${line}: Unexpected quotation mark inside or after field.`
          });
          field += ch;
        } else if (ch === ',') {
          pushField();
        } else if (ch === '\r' && next === '\n') {
          pushField();
          table.push(row);
          row = [];
          line++;
          i++;
          fieldStartLine = line;
        } else if (ch === '\n' || ch === '\r') {
          pushField();
          table.push(row);
          row = [];
          if (ch === '\r' || next !== '\n') line++;
          fieldStartLine = line;
        } else {
          if (field.length === 0) fieldStartLine = line;
          field += ch;
        }
      }
    }

    if (inQuotes) {
      errors.push({ code: 'UNCLOSED_QUOTE', line, message: `Line ${line}: Unclosed quoted field.` });
    }
    if (field.length > 0 || quotedField || row.length > 0) {
      pushField();
      table.push(row);
    }

    const nonEmpty = table.filter((r) => r.some((cell) => String(cell.value || '').trim() !== ''));
    if (nonEmpty.length === 0) {
      return { headers: [], rows: [], errors: [{ code: 'EMPTY_CSV', message: 'CSV contains no data rows.' }], warnings };
    }

    const rawHeaders = nonEmpty[0].map((c) => String(c.value || '').trim());
    const headers = rawHeaders.map(normalizeHeaderKey);
    const seenCanon = new Map();
    headers.forEach((canon, idx) => {
      if (!canon) return;
      if (seenCanon.has(canon)) {
        warnings.push({
          code: 'DUPLICATE_HEADER_ALIAS',
          line: 1,
          message: `Duplicate normalized header "${canon}" from column "${rawHeaders[idx]}" (conflicts with "${rawHeaders[seenCanon.get(canon)]}").`
        });
      } else {
        seenCanon.set(canon, idx);
      }
    });

    const required = ['station', 'latitude', 'longitude', 'structure', 'strike', 'dip'];
    const missing = required.filter((req) => !headers.includes(req));
    if (missing.length > 0) {
      errors.push({
        code: 'MISSING_REQUIRED_HEADERS',
        line: 1,
        message: `Missing required header(s): ${missing.join(', ')}.`
      });
      return { headers, rows: [], errors, warnings };
    }

    const rows = [];
    for (let r = 1; r < nonEmpty.length; r++) {
      const cells = nonEmpty[r];
      const rec = { _line: cells[0]?.line || r + 1 };
      for (let c = 0; c < headers.length; c++) {
        const key = headers[c];
        if (!key) continue;
        const val = cells[c] ? cells[c].value : '';
        if (!(key in rec)) rec[key] = typeof val === 'string' ? val.trim() : val;
      }
      rows.push(rec);
    }

    return { headers, rows, errors, warnings };
  }

  function normalizeObjectRows(inputRows) {
    const errors = [];
    const warnings = [];
    if (!Array.isArray(inputRows) || inputRows.length === 0) {
      return { headers: [], rows: [], errors: [{ code: 'EMPTY_ROWS', message: 'No object rows supplied.' }], warnings };
    }

    // Union-of-keys schema check across all rows (handles heterogeneous sparse objects)
    const headerSet = new Set();
    const seenCanon = new Map();
    for (const item of inputRows) {
      if (!item || typeof item !== 'object') continue;
      for (const rawKey of Object.keys(item)) {
        if (rawKey.startsWith('_')) continue;
        const canon = normalizeHeaderKey(rawKey);
        headerSet.add(canon);
        if (seenCanon.has(canon) && seenCanon.get(canon) !== rawKey) {
          warnings.push({
            code: 'DUPLICATE_HEADER_ALIAS',
            line: item._line || null,
            message: `Duplicate normalized field "${canon}" across keys "${seenCanon.get(canon)}" and "${rawKey}".`
          });
        } else {
          seenCanon.set(canon, rawKey);
        }
      }
    }

    const headers = Array.from(headerSet);
    const required = ['station', 'latitude', 'longitude', 'structure', 'strike', 'dip'];
    const missing = required.filter((req) => !headerSet.has(req));
    if (missing.length > 0) {
      errors.push({
        code: 'MISSING_REQUIRED_HEADERS',
        line: 1,
        message: `Missing required field(s) across dataset: ${missing.join(', ')}.`
      });
      return { headers, rows: [], errors, warnings };
    }

    const rows = inputRows.map((item, idx) => {
      const rec = { _line: item && typeof item._line === 'number' ? item._line : idx + 2 };
      if (!item || typeof item !== 'object') return rec;
      for (const [rawKey, val] of Object.entries(item)) {
        if (rawKey.startsWith('_')) continue;
        const canon = normalizeHeaderKey(rawKey);
        if (!(canon in rec)) {
          rec[canon] = val == null ? '' : String(val).trim();
        }
      }
      return rec;
    });

    return { headers, rows, errors, warnings };
  }

  function parseStrictNumber(raw) {
    if (raw === null || raw === undefined) return NaN;
    const s = String(raw).trim();
    if (s === '') return NaN;
    const n = Number(s);
    return Number.isFinite(n) ? n : NaN;
  }

  function normalizeAngle360(deg) {
    const m = deg % 360;
    return m < 0 ? m + 360 : m;
  }

  function trendPlungeToVector(trendDeg, plungeDeg) {
    const t = (normalizeAngle360(trendDeg) * Math.PI) / 180;
    const p = (plungeDeg * Math.PI) / 180;
    const cp = Math.cos(p);
    return normalizeVec([Math.sin(t) * cp, Math.cos(t) * cp, Math.sin(p)]);
  }

  function vectorToTrendPlunge(vec) {
    const v = toLowerHemisphere(vec);
    if (!v) return { trend: null, plunge: null, formatted: 'N/A' };
    const plungeRad = Math.asin(Math.max(-1, Math.min(1, v[2])));
    const trendDeg = normalizeAngle360((Math.atan2(v[0], v[1]) * 180) / Math.PI);
    const plungeDeg = (plungeRad * 180) / Math.PI;
    return {
      trend: Number(trendDeg.toFixed(1)),
      plunge: Number(Math.max(0, plungeDeg).toFixed(1)),
      formatted: `${trendDeg.toFixed(1).padStart(5, '0')}/${Math.max(0, plungeDeg).toFixed(1)}`
    };
  }

  function planePoleVector(azimuthDeg, dipDeg, convention = 'rhr') {
    const az = normalizeAngle360(azimuthDeg);
    const dipDir = convention === 'dipdir' ? az : normalizeAngle360(az + 90);
    const poleAzRad = (normalizeAngle360(dipDir + 180) * Math.PI) / 180;
    const dipRad = (dipDeg * Math.PI) / 180;
    // Lower-hemisphere pole lies opposite dip direction (trend = dipDir + 180°, plunge = 90° - dip)
    const sinD = Math.sin(dipRad);
    const cosD = Math.cos(dipRad);
    const pole = [Math.sin(poleAzRad) * sinD, Math.cos(poleAzRad) * sinD, cosD];
    return toLowerHemisphere(pole);
  }

  function angleBetweenDeg(a, b, axial = false) {
    const va = normalizeVec(a);
    const vb = normalizeVec(b);
    if (!va || !vb) return null;
    let d = dot(va, vb);
    if (axial) d = Math.abs(d);
    d = Math.max(-1, Math.min(1, d));
    return (Math.acos(d) * 180) / Math.PI;
  }

  function schmidtProject(vec) {
    const v = toLowerHemisphere(vec);
    if (!v) return null;
    const r = Math.sqrt(Math.max(0, 1 - v[2]));
    const horiz = Math.hypot(v[0], v[1]);
    if (horiz < 1e-12) return { x: 0, y: 0 };
    return { x: (v[0] / horiz) * r, y: -(v[1] / horiz) * r };
  }

  function sanitizeVectorBatch(vectors) {
    const valid = [];
    const dropped = [];
    let invalidVectorCount = 0;
    for (let i = 0; i < (vectors || []).length; i++) {
      const n = normalizeVec(vectors[i]);
      if (!n) {
        invalidVectorCount++;
        dropped.push(i);
      } else {
        valid.push(n);
      }
    }
    return { valid, dropped, invalidVectorCount };
  }

  function jacobiEigen3x3(mat, maxIter = 60, eps = 1e-12) {
    if (!Array.isArray(mat) || mat.length !== 3 || mat.some((r) => !Array.isArray(r) || r.length !== 3)) {
      throw new Error('Matrix must be 3x3.');
    }
    const A = mat.map((row) => row.map((v) => {
      if (typeof v !== 'number' || !Number.isFinite(v)) throw new Error('Matrix contains non-finite value.');
      return v;
    }));

    const symErr = Math.max(
      Math.abs(A[0][1] - A[1][0]),
      Math.abs(A[0][2] - A[2][0]),
      Math.abs(A[1][2] - A[2][1])
    );
    if (symErr > 1e-7) {
      throw new Error(`Matrix is not symmetric (max asymmetry=${symErr.toExponential(2)}).`);
    }

    const traceOrig = A[0][0] + A[1][1] + A[2][2];
    const V = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
    let iter = 0;

    for (; iter < maxIter; iter++) {
      let p = 0, q = 1, maxOff = Math.abs(A[0][1]);
      if (Math.abs(A[0][2]) > maxOff) { p = 0; q = 2; maxOff = Math.abs(A[0][2]); }
      if (Math.abs(A[1][2]) > maxOff) { p = 1; q = 2; maxOff = Math.abs(A[1][2]); }
      if (maxOff < eps) break;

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
          A[r][p] = c * arp - s * arq; A[p][r] = A[r][p];
          A[r][q] = s * arp + c * arq; A[q][r] = A[r][q];
        }
      }
      for (let r = 0; r < 3; r++) {
        const vrp = V[r][p], vrq = V[r][q];
        V[r][p] = c * vrp - s * vrq;
        V[r][q] = s * vrp + c * vrq;
      }
    }

    const finalOffDiag = Math.max(Math.abs(A[0][1]), Math.abs(A[0][2]), Math.abs(A[1][2]));
    const converged = finalOffDiag <= eps * 100;

    const pairs = [0, 1, 2].map((i) => ({
      val: A[i][i],
      vec: toLowerHemisphere([V[0][i], V[1][i], V[2][i]]) || [0, 0, 1]
    })).sort((a, b) => b.val - a.val);

    const values = pairs.map((x) => x.val);
    const vectors = pairs.map((x) => x.vec);

    const traceErr = Math.abs(values[0] + values[1] + values[2] - traceOrig);
    const orthoErr = Math.max(
      Math.abs(dot(vectors[0], vectors[1])),
      Math.abs(dot(vectors[0], vectors[2])),
      Math.abs(dot(vectors[1], vectors[2]))
    );

    const recon = [[0, 0, 0], [0, 0, 0], [0, 0, 0]];
    for (let k = 0; k < 3; k++) {
      for (let i = 0; i < 3; i++) {
        for (let j = 0; j < 3; j++) recon[i][j] += values[k] * vectors[k][i] * vectors[k][j];
      }
    }
    let reconErr = 0;
    for (let i = 0; i < 3; i++) {
      for (let j = 0; j < 3; j++) reconErr = Math.max(reconErr, Math.abs(recon[i][j] - mat[i][j]));
    }

    return {
      values,
      vectors,
      iterations: iter,
      diagnostics: {
        converged,
        finalOffDiag: finalOffDiag.toExponential(2),
        traceError: traceErr.toExponential(2),
        maxOrthogonalityError: orthoErr.toExponential(2),
        reconstructionError: reconErr.toExponential(2)
      }
    };
  }

  function computeOrientationTensor(vectors, options = {}) {
    const { valid } = sanitizeVectorBatch(vectors);
    const n = valid.length;
    if (n < 3) return null;

    const threshCfg = options.fabricThresholds || DEFAULT_FABRIC_THRESHOLDS;
    const gapThreshold = Number.isFinite(options.degeneracyThreshold)
      ? options.degeneracyThreshold
      : (threshCfg.degeneracyGap ?? 0.05);

    const T = [[0, 0, 0], [0, 0, 0], [0, 0, 0]];
    for (const v of valid) {
      for (let i = 0; i < 3; i++) {
        for (let j = 0; j < 3; j++) T[i][j] += v[i] * v[j];
      }
    }
    for (let i = 0; i < 3; i++) {
      for (let j = 0; j < 3; j++) T[i][j] /= n;
    }

    const eig = jacobiEigen3x3(T);
    const [s1, s2, s3] = eig.values;
    const epsEig = 1e-9;
    const e1 = Math.max(epsEig, s1);
    const e2 = Math.max(epsEig, s2);
    const e3 = Math.max(epsEig, s3);
    const ln12 = Math.log(e1 / e2);
    const ln23 = Math.log(e2 / e3);
    const k = Math.abs(ln23) > 1e-9 ? Number((ln12 / ln23).toFixed(3)) : null;
    const c = Number(Math.log(e1 / e3).toFixed(3));

    const gap12 = Number((s1 - s2).toFixed(4));
    const gap23 = Number((s2 - s3).toFixed(4));
    const degenerateV12 = gap12 < gapThreshold;
    const degenerateV3 = gap23 < gapThreshold;
    const betaAxisWellDefined = !degenerateV3 && Boolean(eig.diagnostics?.converged);
    const isDegenerate = degenerateV12 || degenerateV3 || !eig.diagnostics?.converged;
    const stability = Number(Math.max(0, Math.min(1, (s1 - s3) / Math.max(1e-6, s1))).toFixed(3));

    return {
      n,
      tensor: T,
      eigenvalues: { s1, s2, s3 },
      eigenvectors: { v1: eig.vectors[0], v2: eig.vectors[1], v3: eig.vectors[2] },
      woodcock: { k, c },
      degeneracy: {
        gap12,
        gap23,
        degenerateV12,
        degenerateV3,
        betaAxisWellDefined,
        isDegenerate,
        threshold: gapThreshold
      },
      diagnostics: eig.diagnostics,
      stability
    };
  }
  function classifyFabric(tensorRes, thresholds = DEFAULT_FABRIC_THRESHOLDS) {
    if (!tensorRes || tensorRes.n < 3 || !tensorRes.eigenvalues || !tensorRes.woodcock) {
      return {
        category: 'Random Distribution',
        subtype: 'Insufficient Sample',
        isHeuristic: true,
        suitableForTensor: false,
        suitableForFoldAnalysis: false,
        suitableForBetaAxis: false,
        reason: 'Fewer than 3 valid non-zero measurements or missing tensor diagnostics.'
      };
    }

    const cfg = { ...DEFAULT_FABRIC_THRESHOLDS, ...(thresholds || {}) };
    const { s1, s2, s3 } = tensorRes.eigenvalues;
    const deg = tensorRes.degeneracy || {};
    const gap23 = Number.isFinite(Number(deg.gap23)) ? Number(deg.gap23) : (s2 - s3);
    const degenerateV3 = Boolean(deg.degenerateV3);
    const isDegenerate = Boolean(deg.isDegenerate);
    const gapThreshold = Number.isFinite(Number(deg.threshold)) ? Number(deg.threshold) : cfg.degeneracyGap;
    const k = tensorRes.woodcock.k;
    const c = tensorRes.woodcock.c;

    const isZeroVarianceArtifact = s1 >= 0.999 && s2 <= 0.001 && s3 <= 0.001;
    const hasStrength = Number.isFinite(c) && c >= cfg.minStrengthC && (s1 - s3) >= cfg.minEigenSpread;
    const isPlanarGirdle = hasStrength && (k === null || !Number.isFinite(k)) && gap23 >= gapThreshold;

    let category = 'Random Distribution';
    let subtype = 'Weak / Isotropic (Heuristic)';
    let suitableForTensor = true;

    if (isZeroVarianceArtifact) {
      category = 'Artifact / Unverified';
      subtype = 'Zero-Variance / Duplicate Cluster (Audit Required)';
      suitableForTensor = false;
    } else if (!hasStrength) {
      category = 'Random Distribution';
      subtype = (!Number.isFinite(c) || c < cfg.minStrengthC) ? 'Weak Concentration (Heuristic)' : 'Low Anisotropy (Heuristic)';
    } else if (isPlanarGirdle) {
      category = 'Girdle';
      subtype = 'Symmetric / Planar Girdle (Heuristic)';
    } else if (k === null || !Number.isFinite(k)) {
      category = 'Random Distribution';
      subtype = 'Degenerate / Ambiguous (Heuristic)';
    } else if (k >= cfg.pointClusterK) {
      category = 'Point Cluster';
      subtype = c >= cfg.strongClusterC ? 'Strong Point Cluster (Heuristic)' : 'Weak Point Cluster (Heuristic)';
    } else {
      category = 'Girdle';
      subtype = c >= cfg.strongClusterC ? 'Strong Girdle (Heuristic)' : 'Weak Girdle (Heuristic)';
    }

    const isGirdle = !isZeroVarianceArtifact && category === 'Girdle';
    const suitableForBetaAxis = isGirdle && tensorRes.n >= 5 && !degenerateV3;

    return {
      category,
      subtype,
      isHeuristic: true,
      isZeroVarianceArtifact,
      isDegenerate: isDegenerate || isZeroVarianceArtifact,
      suitableForTensor,
      suitableForFoldAnalysis: isGirdle && tensorRes.n >= 5,
      suitableForBetaAxis,
      reason: isZeroVarianceArtifact
        ? 'Zero-variance/identical measurements detected; audit for duplicate entries or stuck instrument before fold analysis.'
        : !isGirdle
          ? `${category} (${subtype}); girdle required for beta axis.`
          : tensorRes.n < 5
            ? `Girdle N=${tensorRes.n} (< 5).`
            : degenerateV3
              ? `Degenerate minor eigenvalues (gap23=${gap23}).`
              : 'Eligible for beta-axis (v3).',
      summary: `${subtype} (s1=${s1.toFixed(3)}, s2=${s2.toFixed(3)}, s3=${s3.toFixed(3)})`
    };

    const isGirdle = category === 'Girdle';
    const suitableForBetaAxis = isGirdle && tensorRes.n >= 5 && !degenerateV3;

    return {
      category,
      subtype,
      isHeuristic: true,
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
  }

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
    const R = Math.hypot(sum[0], sum[1], sum[2]);
    const n = clean.length;
    const rBar = R / n;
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
      n,
      invalidVectorCount,
      droppedVectors: dropped,
      metricType: axial ? 'Axial Mean (Hemispherically Aligned)' : 'Directional Fisher Mean (Lower-Hemisphere Projected)',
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

  function mulberry32(seed) {
    let a = seed >>> 0;
    return function () {
      a |= 0;
      a = (a + 0x6D2B79F5) | 0;
      let t = Math.imul(a ^ (a >>> 15), 1 | a);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }

  function runBootstrap(records, options = {}) {
    const iterations = Math.max(20, Math.min(2000, Number(options.iterations) || 200));
    const targetEigenvector = options.targetEigenvector || 'v3';
const requestedMode = options.bootstrapMode === 'station' ? 'station_cluster' : 'record';
    const minValidRatio = Number.isFinite(options.minBootstrapValidRatio) ? options.minBootstrapValidRatio : 0.6;
    const rng = mulberry32(Number(options.seed) || 1);

    const validRecords = (records || []).filter((r) => isValidVector(r && r.vector));
    const stations = Array.from(
      validRecords.reduce((map, r) => {
        const key = String(r.station || `row_${map.size}`);
        if (!map.has(key)) map.set(key, []);
        map.get(key).push(r);
        return map;
      }, new Map()).values()
    );

    const useStationCluster = requestedMode === 'station_cluster' && stations.length >= 2;
    const modeUsed = useStationCluster ? 'station_cluster' : 'record';
    const fallbackReason = requestedMode === 'station_cluster' && !useStationCluster
      ? `Station-cluster bootstrap requires >= 2 stations (found ${stations.length}); fell back to record resampling.`
      : null;
    const uncertaintyScope = modeUsed === 'station_cluster' ? 'station_cluster_dispersion' : 'record_dispersion';

    if (validRecords.length < 5) {
      return {
        status: 'skipped',
        reliable: false,
        requestedMode,
        modeUsed,
        fallbackReason,
        uncertaintyScope,
        metricLabel: 'Bootstrap Dispersion (Not a Parametric Confidence Interval)',
        requestedIterations: iterations,
        evaluatedReplicates: 0,
        excludedReplicates: iterations,
        stationCount: stations.length,
        angularDeviationP95Deg: null,
        rmsDeg: null,
        instabilityReason: 'Fewer than 5 valid records for bootstrap.'
      };
    }

    const baseTensor = computeOrientationTensor(validRecords.map((r) => r.vector), options);
    const baseVec = baseTensor?.eigenvectors?.[targetEigenvector];
    if (!baseVec) {
      return {
        status: 'skipped',
        reliable: false,
        requestedMode,
        modeUsed,
        fallbackReason,
        uncertaintyScope,
        metricLabel: 'Bootstrap Dispersion (Not a Parametric Confidence Interval)',
        requestedIterations: iterations,
        evaluatedReplicates: 0,
        excludedReplicates: iterations,
        stationCount: stations.length,
        angularDeviationP95Deg: null,
        rmsDeg: null,
        instabilityReason: 'Reference eigenvector unavailable.'
      };
    }

    const angles = [];
    let excluded = 0;

    for (let it = 0; it < iterations; it++) {
      const sample = [];
      if (useStationCluster) {
        for (let s = 0; s < stations.length; s++) {
          const group = stations[Math.floor(rng() * stations.length)];
          for (const rec of group) sample.push(rec);
        }
      } else {
        for (let k = 0; k < validRecords.length; k++) {
          sample.push(validRecords[Math.floor(rng() * validRecords.length)]);
        }
      }

      const tRes = computeOrientationTensor(sample.map((r) => r.vector), options);
      const vec = tRes?.eigenvectors?.[targetEigenvector];
      if (!tRes || !vec || tRes.degeneracy?.isDegenerate) {
        excluded++;
        continue;
      }
      const ang = angleBetweenDeg(baseVec, vec, true);
      if (ang !== null && Number.isFinite(ang)) angles.push(ang);
      else excluded++;
    }

    const validRatio = angles.length / iterations;
    const reliable = angles.length >= 10 && validRatio >= minValidRatio;
    angles.sort((a, b) => a - b);

    const p95 = angles.length
      ? Number(angles[Math.min(angles.length - 1, Math.floor(0.95 * (angles.length - 1)))].toFixed(1))
      : null;
    const rms = angles.length
      ? Number(Math.sqrt(angles.reduce((s, x) => s + x * x, 0) / angles.length).toFixed(1))
      : null;

    return {
      status: 'completed',
      reliable,
      requestedMode,
      modeUsed,
      fallbackReason,
      uncertaintyScope,
      metricLabel: 'Bootstrap Dispersion (Not a Parametric Confidence Interval)',
      targetEigenvector,
      requestedIterations: iterations,
      evaluatedReplicates: angles.length,
      excludedReplicates: excluded,
      stationCount: stations.length,
      angularDeviationP95Deg: reliable || options.includeUnreliableBootstrap ? p95 : null,
      rmsDeg: reliable || options.includeUnreliableBootstrap ? rms : null,
      instabilityReason: reliable
        ? null
        : `Low valid replicate ratio (${angles.length}/${iterations}) or unstable eigenvectors.`
    };
  }

  function validateAndNormalizeRecords(rows, opts) {
    const validationErrors = [];
    const warnings = [];
    const mismatchAudit = [];
    const records = [];
    let excludedSpatialCount = 0;

    const approvedSet = new Set((opts.approvedMismatchLines || []).map(Number));
    const stationMap = new Map();

    for (const raw of rows) {
      const line = raw._line || 0;
      const station = String(raw.station || '').trim();
      const structure = String(raw.structure || '').trim().toUpperCase();
      const domain = String(raw.domain || 'DEFAULT').trim() || 'DEFAULT';
      const lithology = String(raw.lithology || '').trim();
      const younging = String(raw.younging || '').trim();
      const meta = STRUCTURE_META[structure];

      const strike = parseStrictNumber(raw.strike);
      const dip = parseStrictNumber(raw.dip);
      const lat = parseStrictNumber(raw.latitude);
      const lon = parseStrictNumber(raw.longitude);

      if (!station) validationErrors.push({ code: 'MISSING_STATION', line, message: `Line ${line}: Missing station ID.` });
      if (!meta) validationErrors.push({ code: 'UNKNOWN_STRUCTURE', line, message: `Line ${line}: Unknown structure "${structure}".` });
      if (!Number.isFinite(strike) || strike < 0 || strike > 360) {
        validationErrors.push({ code: 'INVALID_STRIKE', line, message: `Line ${line}: Invalid strike/azimuth "${raw.strike}".` });
      }
      if (!Number.isFinite(dip) || dip < 0 || dip > 90) {
        validationErrors.push({ code: 'INVALID_DIP', line, message: `Line ${line}: Invalid dip/plunge "${raw.dip}".` });
      }

      const spatialValid = Number.isFinite(lat) && Number.isFinite(lon) && lat >= -90 && lat <= 90 && lon >= -180 && lon <= 180;
      if (!spatialValid) excludedSpatialCount++;

      const rawGen = String(raw.generation || '').trim().toUpperCase();
      const hasInvalidGeneration = rawGen !== '' && !ALLOWED_GENERATIONS.has(rawGen);
      if (hasInvalidGeneration) {
        validationErrors.push({
          code: 'INVALID_GENERATION',
          line,
          message: `Line ${line}: Unknown generation "${raw.generation}". Allowed: F1, F2, F3, S3.`
        });
      }

      const generation = ALLOWED_GENERATIONS.has(rawGen) ? rawGen : (meta ? meta.generation : 'F1');

      const hasMismatch = Boolean(!hasInvalidGeneration && meta && meta.generation !== generation);
      const mismatchApproved = !hasMismatch || approvedSet.has(line);
      if (hasMismatch) {
        const entry = {
          code: 'GENERATION_STRUCTURE_MISMATCH',
          line,
          station,
          structure,
          expectedGeneration: meta.generation,
          suppliedGeneration: generation,
          approved: mismatchApproved
        };
        mismatchAudit.push(entry);
        warnings.push({
          code: 'GENERATION_STRUCTURE_MISMATCH',
          line,
          message: `Line ${line} (${station}): ${structure} expects ${meta.generation}, got ${generation}.`
        });
      }

      if (hasInvalidGeneration || !meta || !Number.isFinite(strike) || strike < 0 || strike > 360 || !Number.isFinite(dip) || dip < 0 || dip > 90) {
        continue;
      }

      const vector = meta.convention === 'plane'
        ? planePoleVector(strike, dip, opts.convention)
        : trendPlungeToVector(strike, dip);
      const projection = schmidtProject(vector);

      const rec = {
        line,
        station,
        latitude: spatialValid ? lat : null,
        longitude: spatialValid ? lon : null,
        spatialValid,
        structure,
        kind: meta.kind,
        generation,
        domain,
        lithology,
        younging,
        strike: normalizeAngle360(strike),
        dip,
        vector,
        projection,
        hasMismatch,
        mismatchApproved
      };
      records.push(rec);

      if (!stationMap.has(station)) stationMap.set(station, []);
      stationMap.get(station).push(rec);
    }

    const stationConflicts = [];
    const stationNotices = [];
    for (const [station, list] of stationMap.entries()) {
      if (list.length < 2) continue;
      const reasons = [];
      const domains = new Set(list.map((r) => r.domain));
      const liths = new Set(list.map((r) => r.lithology).filter(Boolean));
      const validCoords = list.filter((r) => r.spatialValid);
      if (domains.size > 1) reasons.push(`domain drift (${Array.from(domains).join(', ')})`);
      if (liths.size > 1) reasons.push(`lithology drift (${Array.from(liths).join(', ')})`);
      if (validCoords.length >= 2) {
        const dLat = Math.abs(validCoords[0].latitude - validCoords[validCoords.length - 1].latitude);
        const dLon = Math.abs(validCoords[0].longitude - validCoords[validCoords.length - 1].longitude);
        if (dLat > 0.01 || dLon > 0.01) reasons.push('coordinate offset > 0.01 deg');
      }
      if (reasons.length > 0) stationConflicts.push({ station, count: list.length, reasons });
      stationNotices.push({ station, count: list.length, hasConflict: reasons.length > 0 });
    }

    return { records, validationErrors, warnings, mismatchAudit, stationConflicts, stationNotices, excludedSpatialCount };
  }

  function agreementRating(deg) {
    if (deg <= 15) return 'Excellent';
    if (deg <= 30) return 'Good';
    if (deg <= 50) return 'Moderate';
    return 'Divergent';
  }

  function agreementWeight(rating) {
    if (rating === 'Excellent') return 1.0;
    if (rating === 'Good') return 0.75;
    if (rating === 'Moderate') return 0.4;
    return 0.0;
  }

  function normalizeOptions(options = {}) {
    const o = options && typeof options === 'object' ? options : {};
    return {
      convention: o.convention === 'dipdir' ? 'dipdir' : 'rhr',
      domainFilter: o.domainFilter ? String(o.domainFilter) : 'ALL',
      requireMismatchApproval: o.requireMismatchApproval !== false,
      approvedMismatchLines: Array.isArray(o.approvedMismatchLines) ? o.approvedMismatchLines : [],
      maxCorrectableErrors: Number.isFinite(o.maxCorrectableErrors) ? o.maxCorrectableErrors : 3,
      degeneracyThreshold: Number.isFinite(o.degeneracyThreshold) ? o.degeneracyThreshold : 0.05,
      fabricThresholds: { ...DEFAULT_FABRIC_THRESHOLDS, ...(o.fabricThresholds || {}) },
     bootstrapMode: o.bootstrapMode === 'station' ? 'station' : 'record',
      bootstrapIterations: Number.isFinite(o.bootstrapIterations) ? o.bootstrapIterations : 200,
      bootstrapSeed: o.bootstrapSeed,
      minBootstrapValidRatio: Number.isFinite(o.minBootstrapValidRatio) ? o.minBootstrapValidRatio : 0.6,
      includeUnreliableBootstrap: Boolean(o.includeUnreliableBootstrap),
      freezeSnapshot: o.freezeSnapshot !== false
    };
  }

  function safeDeriveSeed(input, explicitSeed) {
    if (typeof explicitSeed === 'number' && Number.isFinite(explicitSeed)) return explicitSeed >>> 0;
    const text = typeof input === 'string' ? input : JSON.stringify(input || '');
    let h = 2166136261;
    for (let i = 0; i < Math.min(text.length, 4096); i++) {
      h ^= text.charCodeAt(i);
      h = Math.imul(h, 16777619);
    }
    return h >>> 0;
  }

  function runAnalysis(input, options = {}) {
    const stageLog = [];
    const recordStage = (name, status, summary, detail = null) => {
      stageLog.push({ stage: stageLog.length + 1, name, status, summary, detail });
    };

    let opts, seed;
    try {
      opts = normalizeOptions(options);
      seed = safeDeriveSeed(input, opts.bootstrapSeed);
    } catch (err) {
      recordStage('Import', 'failed', err.message);
      for (let i = 1; i < PIPELINE_STAGES.length; i++) recordStage(PIPELINE_STAGES[i], 'skipped', 'Halted before import.');
      const haltedSnap = {
        engineVersion: ENGINE_VERSION,
        halted: true,
        haltReason: err.message,
        pipelineCounts: { passed: 0, warned: 0, skipped: PIPELINE_STAGES.length - 1, blocked: 0, failed: 1 },
        stageLog
      };
      haltedSnap.findingsReport = buildFindingsReport(haltedSnap);
      return deepFreezeSafe(haltedSnap);
    }

    const finalize = (payload) => {
      const pipelineCounts = stageLog.reduce((acc, s) => {
        acc[s.status] = (acc[s.status] || 0) + 1;
        return acc;
      }, { passed: 0, warned: 0, skipped: 0, blocked: 0, failed: 0 });
      const snap = {
        engineVersion: ENGINE_VERSION,
        generatedAt: new Date().toISOString(),
        projection: 'schmidt_equal_area',
        options: opts,
        pipelineCounts,
        stageLog,
        ...payload
      };
      snap.findingsReport = buildFindingsReport(snap);
      return opts.freezeSnapshot ? deepFreezeSafe(snap) : snap;
    };

    let parsed;
    try {
      parsed = typeof input === 'string'
        ? parseCsvRFC4180(input)
        : Array.isArray(input)
          ? normalizeObjectRows(input)
          : (() => { throw new Error('Expected CSV string or object array.'); })();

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
        return finalize({
          halted: true,
          haltReason: 'Validation threshold exceeded or zero valid records.',
          parsedHeaders: parsed.headers,
          validationErrors: validated.validationErrors,
          warnings: [...parsed.warnings, ...validated.warnings],
          mismatchAudit: validated.mismatchAudit,
          stationNotices: validated.stationNotices,
          stationConflicts: validated.stationConflicts,
          excludedSpatialCount: validated.excludedSpatialCount,
          records: validated.records
        });
      }
      recordStage('Validation', errCount > 0 || validated.warnings.length > 0 || validated.stationConflicts.length > 0 ? 'warned' : 'passed', `${validated.records.length} valid records, ${errCount} error(s), ${validated.mismatchAudit.length} mismatch(es).`);
    } catch (err) {
      recordStage('Validation', 'failed', err.message);
      for (let i = 2; i < PIPELINE_STAGES.length; i++) recordStage(PIPELINE_STAGES[i], 'skipped', 'Halted due to validation exception.');
      return finalize({ halted: true, haltReason: err.message, records: [] });
    }

    const domains = Array.from(new Set(validated.records.map((r) => r.domain)));
    const unknownDomain = opts.domainFilter !== 'ALL' && !domains.includes(opts.domainFilter);
    const effectiveRecords = unknownDomain
      ? []
      : opts.domainFilter === 'ALL'
        ? validated.records
        : validated.records.filter((r) => r.domain === opts.domainFilter);

    const domainSelectionError = unknownDomain
      ? { code: 'UNKNOWN_DOMAIN', requestedDomain: opts.domainFilter, availableDomains: domains, message: `Domain "${opts.domainFilter}" not found. Select a valid domain or ALL.` }
      : null;

    recordStage('Geometry Routing', unknownDomain ? 'blocked' : effectiveRecords.length > 0 ? 'passed' : 'warned', unknownDomain ? 'Blocked: 0 records for requested domain.' : `Routed ${effectiveRecords.length} records.`);
    recordStage('Domain Partitioning', unknownDomain ? 'blocked' : 'passed', unknownDomain ? domainSelectionError.message : `Active domain: ${opts.domainFilter} (${domains.length} available).`);

    // Scope approvalGate strictly to active selection (including S3)
    const unapprovedScoped = effectiveRecords.filter((r) => r.hasMismatch && !r.mismatchApproved);
    const approvalGate = {
      scope: unknownDomain ? 'blocked' : opts.domainFilter,
      required: opts.requireMismatchApproval,
      unapprovedLines: unapprovedScoped.map((r) => r.line),
      blocked: !unknownDomain && opts.requireMismatchApproval && unapprovedScoped.length > 0
    };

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

      const tensor = planes.length >= 3
        ? computeOrientationTensor(planes.map((p) => p.vector), {  fabricThresholds: opts.fabricThresholds })
        : null;
      const fabric = classifyFabric(tensor, opts.fabricThresholds);
      if (tensor && tensor.n >= 3) anyTensor = true;

      let betaAxis = { status: 'Not Calculated', reportingTier, reason: fabric.reason };
      let bootstrap = null;
      if (fabric.suitableForBetaAxis && tensor && isValidVector(tensor.eigenvectors?.v3)) {
        const betaVec = tensor.eigenvectors.v3;
        betaAxis = { status: 'Calculated', reportingTier, ...vectorToTrendPlunge(betaVec), vector: betaVec };
        bootstrap = {
          ...runBootstrap(planes, {
            iterations: opts.bootstrapIterations,
            axial: true,
            targetEigenvector: 'v3',
            seed: seed + phaseKey.charCodeAt(1),
            bootstrapMode: opts.bootstrapMode,
            degeneracyThreshold: opts.degeneracyThreshold,
            fabricThresholds: opts.fabricThresholds,
            minBootstrapValidRatio: opts.minBootstrapValidRatio,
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
        phase: phaseKey,
        spec,
        reportingTier,
        polyphaseContext: spec.refoldingNote,
        counts: { total: phaseRows.length, planes: planes.length, foldAxes: axes.length, lineations: lineations.length },
        approval: { required: opts.requireMismatchApproval, unapprovedLines: unapprovedRows.map((r) => r.line), status: phaseBlocked ? 'pending_mismatch_approval' : 'approved_or_clean' },
        tensor: tensor ? { ...tensor, reportingTier } : null,
        fabric: { ...fabric, reportingTier },
        betaAxis,
        bootstrap,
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
    const s3Unapproved = s3Rows.filter((r) => r.hasMismatch && !r.mismatchApproved);
    const s3Blocked = opts.requireMismatchApproval && s3Unapproved.length > 0;
    const s3Summary = {
      count: s3Rows.length,
      reportingTier: s3Blocked ? 'provisional_pending_approval' : 'approved',
      unapprovedLines: s3Unapproved.map((r) => r.line),
      fisher: s3Rows.length ? computeFisherStats(s3Rows.map((r) => r.vector), true) : null,
      note: 'S3 isolated as later planar fabric; never merged into F1-F3.'
    };

    recordStage('Phase Partitioning', unknownDomain ? 'blocked' : effectiveRecords.length ? 'passed' : 'skipped', 'Partitioned by allowed Generation.');
    recordStage('Tensor Analysis', anyTensor ? 'passed' : 'skipped', anyTensor ? 'Tensors computed.' : 'No phase met N >= 3.');
    recordStage('Eigenvalue Analysis', anyTensor ? 'passed' : 'skipped', anyTensor ? 'Jacobi eigendecomposition done.' : 'Skipped.');
    recordStage('Woodcock Analysis', anyTensor ? 'passed' : 'skipped', anyTensor ? 'Woodcock K/C done.' : 'Skipped.');
    recordStage('Fabric Classification', anyTensor ? 'passed' : 'skipped', anyTensor ? 'Fabrics classified (heuristic).' : 'Skipped.');
    recordStage('Suitability Filter', approvalGate.blocked ? 'blocked' : anyBeta ? 'passed' : 'warned', approvalGate.blocked ? 'Unapproved mismatch(es) in active scope.' : anyBeta ? 'Suitability passed.' : 'No phase eligible for beta axis.');
    recordStage('Processor Selection', 'passed', `bootstrap=${opts.bootstrapMode}, freeze=${opts.freezeSnapshot}.`);
    recordStage('Beta-axis Calculation', anyBeta ? 'passed' : 'skipped', anyBeta ? 'Beta axes computed.' : 'Suppressed.');
    recordStage('Bootstrap', anyBootstrap ? 'passed' : 'skipped', anyBootstrap ? 'Bootstrap complete.' : 'No eligible phase.');
    recordStage('Fisher Statistics', effectiveRecords.length ? 'passed' : 'skipped', 'Fisher/axial stats done.');
    recordStage('Measured Fold Axis Comparison', anyFoldComp ? 'passed' : 'skipped', anyFoldComp ? 'Fold-axis comparisons done.' : 'No evidence.');
    recordStage('Measured Lineation Comparison', anyLineationComp ? 'passed' : 'skipped', anyLineationComp ? 'Lineation comparisons done.' : 'No evidence.');
    recordStage('Evidence Matrix', unknownDomain ? 'blocked' : 'passed', 'Matrix assembled.');

    const activeStations = new Set(effectiveRecords.map((r) => r.station)).size;
    const activeDomains = Array.from(new Set(effectiveRecords.map((r) => r.domain)));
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
    // Domain coverage reflects active analysis scope (not external domains in single-domain runs)
    const domainFactor = !unknownDomain && activeDomains.length >= 2 ? 15 : 0;
    const agreementFactor = bestApprovedFoldWeight * 18 + bestApprovedLineWeight * 12;
    // Spatial coordinate exclusions are reported separately and do not penalize structural quality
    const penalty = Math.min(45, activeConflicts.length * 5 + activeUnapproved * 6 + (activeMismatches.length - activeUnapproved) * 2);
    const score = unknownDomain ? 0 : Number(Math.max(0, Math.min(MAX_QUALITY_SCORE, tensorFactor + uncertaintyFactor + samplingFactor + domainFactor + agreementFactor - penalty)).toFixed(1));

    const qualityAssessment = {
      metricLabel: 'Analytical Quality Score (Non-Probabilistic Heuristic; Not a Confidence Interval)',
      scope: unknownDomain ? 'blocked' : opts.domainFilter,
      score,
      maxAllowed: MAX_QUALITY_SCORE,
      spatialExclusionNotice: `${activeExcluded} active record(s) excluded from spatial map (reported separately from structural quality).`,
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
    if (approvalGate.blocked) recommendations.push(`Approve or correct mismatch line(s) in active scope: ${approvalGate.unapprovedLines.join(', ')}.`);
    if (!effectiveRecords.some((r) => r.kind === 'lineation')) recommendations.push('Measure lineations (L1-L3).');
    if (!effectiveRecords.some((r) => r.kind === 'fold_axis')) recommendations.push('Measure hinge orientations (FA1-FA3).');
    recordStage('Recommendations Engine', 'passed', `${recommendations.length} recommendation(s).`);

    const limitations = [];
    if (unknownDomain) limitations.push('Requested domain not found; analysis blocked.');
    if (approvalGate.blocked) limitations.push('Report-grade conclusions withheld due to unapproved mismatches in active scope.');
    if (activeExcluded > 0) limitations.push(`${activeExcluded} selected record(s) excluded from spatial map (separate from structural quality score).`);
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
      activeDomains,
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
    const approvalRequired = snapshot.approvalGate?.required ?? snapshot.options?.requireMismatchApproval ?? true;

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
      const unapprovedLines = Array.isArray(p.approval?.unapprovedLines) ? p.approval.unapprovedLines : [];
      const hasUnapproved = unapprovedLines.length > 0;
      const effectiveTier = hasUnapproved
        ? (approvalRequired ? 'provisional_pending_approval' : 'provisional_approval_bypassed')
        : (!isApproved ? 'provisional_pending_approval' : 'approved');

      const summary = {
        generation: key,
        reportingTier: effectiveTier,
        approvalGateBypassed: !approvalRequired && hasUnapproved,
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
          uncertaintyScope: boot.uncertaintyScope,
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

      if (p.counts && p.counts.total > 0) {
        if (effectiveTier !== 'approved') {
          const lineLabel = hasUnapproved ? unapprovedLines.join(', ') : 'unspecified';
          const tag = approvalRequired
            ? 'PROVISIONAL — APPROVAL PENDING'
            : 'PROVISIONAL — APPROVAL GATE BYPASSED (UNVERIFIED)';
          findings.push(`${key} [${tag}]: ${p.counts.total} record(s) include mismatch line(s) ${lineLabel}; excluded from geologist-verified conclusions.`);
          if (!approvalRequired && hasUnapproved) {
            limitations.push(`${key}: Approval gate was bypassed for mismatch line(s) ${lineLabel}; treat as unverified override, not geologist-approved.`);
          }
        } else if (p.betaAxis && p.betaAxis.status === 'Calculated') {
          const bootText = boot && boot.reliable && boot.angularDeviationP95Deg != null
            ? `bootstrap dispersion P95 ${boot.angularDeviationP95Deg}° (${boot.modeUsed}, ${boot.evaluatedReplicates}/${boot.requestedIterations} valid)`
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
      const s3 = snapshot.s3Summary;
      const s3Fisher = s3.fisher;
      const s3Unapproved = Array.isArray(s3.unapprovedLines) ? s3.unapprovedLines : [];
      const s3HasUnapproved = s3Unapproved.length > 0;
      const s3Tier = s3HasUnapproved
        ? (approvalRequired ? 'provisional_pending_approval' : 'provisional_approval_bypassed')
        : (s3.reportingTier || 'approved');

      generationSummaries.push({
        generation: 'S3',
        reportingTier: s3Tier,
        approvalGateBypassed: !approvalRequired && s3HasUnapproved,
        polyphaseContext: s3.note || '',
        counts: { total: s3.count, planes: s3.count, foldAxes: 0, lineations: 0 },
        fabricCategory: 'Later Planar Fabric (Isolated)',
        fabricSubtype: 'Post-F3 / Cleavage-Crenulation Plane',
        woodcock: null,
        eigenvalues: null,
        degeneracy: null,
        poleMaximaOrMean: s3Fisher ? s3Fisher.meanOrientation : null,
        planeRBar: s3Fisher ? s3Fisher.rBar : null,
        betaAxis: 'Not Applicable (S3)',
        betaVector: null,
        bootstrap: null,
        measuredFoldAxis: null,
        foldAxisDiffDeg: null,
        foldAxisRating: 'No Evidence',
        measuredLineation: null,
        lineationDiffDeg: null,
        lineationRating: 'No Evidence',
        interpretationStatus: 'isolated_fabric',
        interpretation: s3.note || ''
      });

      const s3Suffix = s3HasUnapproved ? ` (mismatch lines: ${s3Unapproved.join(', ')})` : '';
      const s3Note = !approvalRequired && s3HasUnapproved ? ' — approval gate bypassed (unverified override)' : '';
      findings.push(`S3 [${s3Tier}]: ${s3.count} planar record(s) isolated from F1–F3; mean pole ${s3Fisher ? s3Fisher.meanOrientation : 'n/a'}${s3Suffix}${s3Note}.`);
      if (!approvalRequired && s3HasUnapproved) {
        limitations.push(`S3: Approval gate was bypassed for mismatch line(s) ${s3Unapproved.join(', ')}; treat as unverified override, not geologist-approved.`);
      }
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
        basis: 'Computed strictly from inter-angle between geologist-approved phase β-axes (v3); outcrop closure and facing criteria are still required to confirm Ramsay classes.'
      };
      findings.push(`Interference (${pattern}): ${pairs.map((x) => `${x.pair} = ${x.angleDeg}°`).join(', ')}.`);
    } else {
      interferenceAssessment = {
        status: 'single_or_unapproved_phase',
        pattern: 'Insufficient Approved Multi-Phase Axes',
        pairs: [],
        basis: 'At least two geologist-approved phases with calculated β-axes are required to test axis-angle interference.'
      };
    }

    const uniqueLimitations = Array.from(new Set(limitations));
    const uniqueRecommendations = Array.from(new Set(recommendations));
    const reportStatus = snapshot.approvalGate && snapshot.approvalGate.blocked
      ? 'provisional'
      : (!approvalRequired && generationSummaries.some((g) => g.approvalGateBypassed)
        ? 'provisional_bypassed'
        : 'complete');

    const mdLines = [
      `# Structural Analysis Findings Report (v${snapshot.engineVersion})`,
      `- Active Domain: **${snapshot.activeDomain || 'Blocked'}** | Status: **${reportStatus}** | Quality Score (Heuristic, Cap 95): **${snapshot.qualityAssessment?.score ?? 'N/A'}%**`,
      `- Interference Assessment: **${interferenceAssessment.pattern}** (${interferenceAssessment.basis})`,
      '',
      '## Key Findings',
      ...(findings.length ? findings.map((f) => `- ${f}`) : ['- No active generation findings.']),
      '',
      '## Generation Summary',
      '| Gen | Tier | Fabric | Beta Axis | Pole Mean | FA Diff | Bootstrap P95 (Dispersion) |',
      '| --- | --- | --- | --- | --- | --- | --- |',
      ...generationSummaries.map(
        (g) =>
          `| ${g.generation} | ${g.reportingTier} | ${g.fabricSubtype} | ${g.betaAxis} | ${g.poleMaximaOrMean || '—'} | ${g.foldAxisDiffDeg != null ? `${g.foldAxisDiffDeg}° (${g.foldAxisRating})` : '—'} | ${g.bootstrap && g.bootstrap.angularDeviationP95Deg != null ? `${g.bootstrap.angularDeviationP95Deg}°` : '—'} |`
      ),
      '',
      '## Limitations',
      ...(uniqueLimitations.length ? uniqueLimitations.map((l) => `- ${l}`) : ['- None flagged.']),
      '',
      '## Recommendations',
      ...(uniqueRecommendations.length ? uniqueRecommendations.map((r) => `- ${r}`) : ['- None.'])
    ];

    return {
      title: `Structural Analysis Findings Report — Domain ${snapshot.activeDomain || 'Blocked'}`,
      status: reportStatus,
      summary: snapshot.regionalEvolution || '',
      generationSummaries,
      interferenceAssessment,
      findings,
      limitations: uniqueLimitations,
      recommendations: uniqueRecommendations,
      markdown: mdLines.join('\n')
    };
  }
 
    if (snapshot.s3Summary && snapshot.s3Summary.count > 0) {
      const s3 = snapshot.s3Summary;
      const s3Fisher = s3.fisher;
      const s3Unapproved = Array.isArray(s3.unapprovedLines) ? s3.unapprovedLines : [];
      const s3Tier = s3Unapproved.length > 0
        ? (approvalRequired ? 'provisional_pending_approval' : 'provisional_approval_bypassed')
        : (s3.reportingTier || 'approved');

      generationSummaries.push({
        generation: 'S3',
        reportingTier: s3Tier,
        polyphaseContext: s3.note || '',
        counts: { total: s3.count, planes: s3.count, foldAxes: 0, lineations: 0 },
        fabricCategory: 'Later Planar Fabric (Isolated)',
        fabricSubtype: 'Post-F3 / Cleavage-Crenulation Plane',
        woodcock: null,
        eigenvalues: null,
        degeneracy: null,
        poleMaximaOrMean: s3Fisher ? s3Fisher.meanOrientation : null,
        planeRBar: s3Fisher ? s3Fisher.rBar : null,
        betaAxis: 'Not Applicable (S3)',
        betaVector: null,
        bootstrap: null,
        measuredFoldAxis: null,
        foldAxisDiffDeg: null,
        foldAxisRating: 'No Evidence',
        measuredLineation: null,
        lineationDiffDeg: null,
        lineationRating: 'No Evidence',
        interpretationStatus: 'isolated_fabric',
        interpretation: s3.note || ''
      });
      const s3Suffix = s3Unapproved.length > 0 ? ` (unapproved lines: ${s3Unapproved.join(', ')})` : '';
      findings.push(`S3 [${s3Tier}]: ${s3.count} planar record(s) isolated from F1–F3; mean pole ${s3Fisher ? s3Fisher.meanOrientation : 'n/a'}${s3Suffix}.`);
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
      `- Active Domain: **${snapshot.activeDomain || 'Blocked'}** | Quality Score (Heuristic, Cap 95): **${snapshot.qualityAssessment?.score ?? 'N/A'}%**`,
      `- Interference Assessment: **${interferenceAssessment.pattern}** (${interferenceAssessment.basis})`,
      '',
      '## Key Findings',
      ...(findings.length ? findings.map((f) => `- ${f}`) : ['- No active generation findings.']),
      '',
      '## Generation Summary',
      '| Gen | Tier | Fabric | Beta Axis | Pole Mean | FA Diff | Bootstrap P95 (Dispersion) |',
      '| --- | --- | --- | --- | --- | --- | --- |',
      ...generationSummaries.map(
        (g) =>
          `| ${g.generation} | ${g.reportingTier} | ${g.fabricSubtype} | ${g.betaAxis} | ${g.poleMaximaOrMean || '—'} | ${g.foldAxisDiffDeg != null ? `${g.foldAxisDiffDeg}° (${g.foldAxisRating})` : '—'} | ${g.bootstrap && g.bootstrap.angularDeviationP95Deg != null ? `${g.bootstrap.angularDeviationP95Deg}°` : '—'} |`
      ),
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

  const FROZEN_PIPELINE_STAGES = Object.freeze([...PIPELINE_STAGES]);
  const FROZEN_ALLOWED_GENERATIONS = Object.freeze(Array.from(ALLOWED_GENERATIONS));

  return {
    ENGINE_VERSION,
    PIPELINE_STAGES: FROZEN_PIPELINE_STAGES,
    PHASE_MAP: deepFreezeSafe({ ...PHASE_MAP }),
    STRUCTURE_META: deepFreezeSafe({ ...STRUCTURE_META }),
    DEFAULT_FABRIC_THRESHOLDS: deepFreezeSafe({ ...DEFAULT_FABRIC_THRESHOLDS }),
    getPipelineStages: () => [...FROZEN_PIPELINE_STAGES],
    getAllowedGenerations: () => [...FROZEN_ALLOWED_GENERATIONS],
    hasAllowedGeneration: (gen) => ALLOWED_GENERATIONS.has(String(gen || '').trim().toUpperCase()),
    parseCsvRFC4180,
    normalizeObjectRows,
    validateAndNormalizeRecords,
    schmidtProject,
    planePoleVector,
    trendPlungeToVector,
    vectorToTrendPlunge,
    angleBetweenDeg,
    jacobiEigen3x3,
    computeOrientationTensor,
    classifyFabric,
    computeFisherStats,
    runBootstrap,
    buildFindingsReport,
    runAnalysis,
    deepFreezeSafe
  };
});
