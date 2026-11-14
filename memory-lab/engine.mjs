// Spatial addresses always read outermost map first. Chronological paths reverse them.
export const bits = d => [(Number(d) - 1) % 2, Math.floor((Number(d) - 1) / 2)];
export const alphabet = ['1', '2', '3', '4'];
export function normalizeRules(words) {
  return [...new Set(words.map(w => String(w).trim()).filter(Boolean))].sort();
}
export function addressBounds(word) {
  let x = 0, y = 0, scale = 1;
  for (const d of word) { scale /= 2; const [bx, by] = bits(d); x += bx * scale; y += by * scale; }
  return {x, y, size: scale};
}
export function addressAt(x, y, depth) {
  x = Math.min(1 - Number.EPSILON, Math.max(0, x));
  y = Math.min(1 - Number.EPSILON, Math.max(0, y));
  let word = '';
  for (let k = 0; k < depth; k++) {
    x *= 2; y *= 2; const bx = Math.floor(x), by = Math.floor(y);
    word += 1 + bx + 2 * by; x -= bx; y -= by;
  }
  return word;
}
export function firstViolation(word, rules) {
  for (let end = 1; end <= word.length; end++)
    for (const rule of rules) if (word.slice(0, end).endsWith(rule)) return {rule, start: end - rule.length, end};
  return null;
}
export function automaton(words) {
  const rules = normalizeRules(words);
  if (rules.some(w => !/^[1-4]{1,6}$/.test(w))) throw new Error('Use words of 1–6 digits, each between 1 and 4.');
  const prefixes = new Set(['']);
  for (const w of rules) for (let k = 1; k < w.length; k++) prefixes.add(w.slice(0, k));
  const states = [...prefixes].filter(s => !firstViolation(s, rules));
  const transitions = states.map(s => alphabet.map(d => {
    const word = s + d;
    if (rules.some(w => word.endsWith(w))) return -1;
    let next = '';
    for (const p of states) if (word.endsWith(p) && p.length > next.length) next = p;
    return states.indexOf(next);
  }));
  // Remove states with no infinite continuation. These are not cylinders of the attractor.
  const live = states.map(() => true);
  let changed = true;
  while (changed) { changed = false; transitions.forEach((row, i) => {
    if (live[i] && !row.some(j => j >= 0 && live[j])) { live[i] = false; changed = true; }
  }); }
  return {rules, states, transitions, live};
}
export function counts(machine, depth = 12) {
  let v = machine.states.map((_, i) => i === 0 && machine.live[0] ? 1 : 0);
  const out = [v[0]];
  for (let k = 0; k < depth; k++) {
    const next = v.map(() => 0);
    machine.transitions.forEach((row, i) => row.forEach(j => { if (j >= 0 && machine.live[j]) next[j] += v[i]; }));
    v = next; out.push(v.reduce((a, b) => a + b, 0));
  }
  return out;
}
export function spectralRadius(machine) {
  // Tarjan SCC decomposition avoids transient-state bias in power iteration.
  const {transitions: edges, live} = machine;
  let serial = 0; const idx = new Map(), low = new Map(), stack = [], on = new Set(), components = [];
  function visit(i) {
    idx.set(i, serial); low.set(i, serial++); stack.push(i); on.add(i);
    for (const j of edges[i]) if (j >= 0 && live[j]) {
      if (!idx.has(j)) { visit(j); low.set(i, Math.min(low.get(i), low.get(j))); }
      else if (on.has(j)) low.set(i, Math.min(low.get(i), idx.get(j)));
    }
    if (idx.get(i) === low.get(i)) { const c = []; let j; do { j = stack.pop(); on.delete(j); c.push(j); } while (j !== i); components.push(c); }
  }
  if (!live[0]) return 0;
  visit(0);
  let best = 0;
  for (const c of components) {
    const positions = new Map(c.map((s, i) => [s, i]));
    if (c.length === 1 && !edges[c[0]].includes(c[0])) continue;
    let v = c.map(() => 1), lambda = 1;
    for (let step = 0; step < 3000; step++) {
      const w = c.map((s, i) => v[i] + edges[s].reduce((sum, j) => sum + (positions.has(j) ? v[positions.get(j)] : 0), 0));
      const norm = Math.max(...w); const next = w.map(x => x / norm);
      const error = Math.max(...next.map((x, i) => Math.abs(x - v[i])));
      v = next; lambda = norm - 1; if (error < 1e-12) break;
    }
    best = Math.max(best, lambda);
  }
  return best;
}
export function raster(machine, depth) {
  const side = 2 ** depth, pixels = new Uint8Array(side * side);
  if (!machine.live[0]) return {pixels, side, count: 0};
  let count = 0;
  function walk(state, level, x, y) {
    if (level === depth) { pixels[(side - 1 - y) * side + x] = 1; count++; return; }
    machine.transitions[state].forEach((next, k) => {
      if (next >= 0 && machine.live[next]) walk(next, level + 1, x * 2 + k % 2, y * 2 + Math.floor(k / 2));
    });
  }
  walk(0, 0, 0, 0); return {pixels, side, count};
}
export function stateFor(machine, word) {
  let state = 0;
  for (const d of word) { state = machine.transitions[state][Number(d) - 1]; if (state < 0) return -1; }
  return state;
}
export function chronologicalMatrix(rules) {
  return alphabet.map(i => alphabet.map(j => !firstViolation(j + i, rules)));
}
export function compileRome(rules) {
  if (rules.some(w => w.length !== 2)) return {error: 'The Rome construction here applies to forbidden pairs.'};
  const matrix = chronologicalMatrix(rules);
  const romes = [0, 1, 2, 3].filter(j => matrix.every(row => row[j]));
  if (!romes.length) return {romes: [], words: [], error: 'No Rome: this particular conversion is unavailable.'};
  const non = [0, 1, 2, 3].filter(i => !romes.includes(i));
  const reachable = new Set(romes); let changed = true;
  while (changed) { changed = false; for (const i of [...reachable]) matrix[i].forEach((ok, j) => { if (ok && !reachable.has(j)) {reachable.add(j); changed = true;} }); }
  if (non.some(i => !reachable.has(i))) return {romes, words: [], error: 'Some non-Rome states cannot be reached from a Rome.'};
  const active = new Set(), done = new Set();
  function cyclic(i) { if (active.has(i)) return true; if (done.has(i)) return false; active.add(i); for (const j of non) if (matrix[i][j] && cyclic(j)) return true; active.delete(i); done.add(i); return false; }
  if (non.some(cyclic)) return {romes, words: [], error: 'A non-Rome cycle produces infinitely many paths in this conversion.'};
  const words = [];
  function walk(i, word) { words.push(word); for (const j of non) if (matrix[i][j]) walk(j, String(j + 1) + word); }
  for (const r of romes) walk(r, String(r + 1));
  return {romes, words: words.sort((a, b) => a.length - b.length || a.localeCompare(b))};
}
export function seededRandom(seed = 2026) {
  return () => { seed |= 0; seed = seed + 0x6D2B79F5 | 0; let t = Math.imul(seed ^ seed >>> 15, 1 | seed); t ^= t + Math.imul(t ^ t >>> 7, 61 | t); return ((t ^ t >>> 14) >>> 0) / 4294967296; };
}
export function chaosPoints(rules, n, bias = 1, seed = 2026) {
  // A spatial word abc forbids chronological c,b,a.
  const machine = automaton(rules.map(w => [...w].reverse().join('')));
  const random = seededRandom(seed); let state = 0, x = .37, y = .61;
  const points = [];
  if (!machine.live[0]) return points;
  for (let step = 0; step < n + 80; step++) {
    const choices = machine.transitions[state].map((s, k) => ({s, k, weight: k === 3 ? bias : 1})).filter(o => o.s >= 0 && machine.live[o.s]);
    if (!choices.length) break;
    let p = random() * choices.reduce((v, o) => v + o.weight, 0), choice = choices.at(-1);
    for (const o of choices) { p -= o.weight; if (p < 0) {choice = o; break;} }
    state = choice.s; x = (x + choice.k % 2) / 2; y = (y + Math.floor(choice.k / 2)) / 2;
    if (step >= 80) points.push([x, y]);
  }
  return points;
}

export function mysteryStream(kind, n, seed = 717) {
  // Three known generators; their identities are hidden only in the teaching UI.
  const random = seededRandom(seed), points = [], pairs = Array(16).fill(0);
  let previous = 1, x = .37, y = .61;
  for (let step = 0; step < n + 80; step++) {
    const weights = [1,1,1,1];
    if (previous === 1) weights[3] = kind === 'forbidden' ? 0 : kind === 'rare' ? .003 : 1;
    let p = random() * weights.reduce((a,b)=>a+b,0), k = 3;
    for (let i=0;i<4;i++){p-=weights[i];if(p<0){k=i;break;}}
    const current=k+1;
    x=(x+k%2)/2;y=(y+Math.floor(k/2))/2;
    if(step>=80){points.push([x,y]);pairs[k*4+previous-1]++;}
    previous=current;
  }
  return {points,pairs};
}

// One random run of the chaos game, taken a step at a time. step(bias) applies one allowed map,
// chosen with weight `bias` for map 4 and weight 1 for the others. It returns the map applied, the
// new point and the maps that may come next. With the same seed and bias, the points from step 81
// on are the points of chaosPoints.
export function createWalk(rules, seed = 2026) {
  const machine = automaton(rules.map(w => [...w].reverse().join('')));
  const random = seededRandom(seed); let state = 0, x = .37, y = .61;
  const allowed = s => machine.transitions[s].map((t, k) => ({s: t, k})).filter(o => o.s >= 0 && machine.live[o.s]);
  return {
    // maps that may be applied next
    get next() { return machine.live[0] ? allowed(state).map(o => o.k + 1) : []; },
    step(bias = 1) {
      if (!machine.live[0]) return null;
      const choices = allowed(state).map(o => ({...o, weight: o.k === 3 ? bias : 1}));
      if (!choices.length) return null;
      let p = random() * choices.reduce((v, o) => v + o.weight, 0), choice = choices.at(-1);
      for (const o of choices) { p -= o.weight; if (p < 0) { choice = o; break; } }
      state = choice.s; x = (x + choice.k % 2) / 2; y = (y + Math.floor(choice.k / 2)) / 2;
      return {map: choice.k + 1, x, y, next: allowed(state).map(o => o.k + 1)};
    }
  };
}
// The dimension that Moran's equation gives for similarities with ratios 2^(-length): the s with Σ 2^(-length·s) = 1.
// The lengths are those of the address words of non-overlapping pieces.
export function moranDimension(words) {
  let lo = 0, hi = 2;
  for (let k = 0; k < 80; k++) { const s = (lo + hi) / 2; if (words.reduce((sum, w) => sum + 2 ** (-w.length * s), 0) > 1) lo = s; else hi = s; }
  return (lo + hi) / 2;
}
// Mauldin and Williams (1988), Theorems 4 and 5. The limit set always has positive Hausdorff measure in its own
// dimension D. The measure is finite exactly when no path leads from one strongly connected part of the graph
// with the largest growth factor to another such part. With such a path the set is still a countable union of
// pieces of finite measure, but its total measure is infinite.
// Returns null for the empty set, otherwise {finite, parts, factor}: whether the measure is finite, how many
// strongly connected parts have the largest growth factor, and that factor.
export function measureClass(machine) {
  const {transitions: edges, live} = machine;
  if (!live[0]) return null;
  const next = i => edges[i].filter(j => j >= 0 && live[j]);
  // strongly connected parts among the states that can be reached from the start (Tarjan)
  let serial = 0; const index = new Map(), low = new Map(), stack = [], on = new Set(), parts = [];
  (function visit(i) {
    index.set(i, serial); low.set(i, serial++); stack.push(i); on.add(i);
    for (const j of next(i)) {
      if (!index.has(j)) { visit(j); low.set(i, Math.min(low.get(i), low.get(j))); }
      else if (on.has(j)) low.set(i, Math.min(low.get(i), index.get(j)));
    }
    if (index.get(i) === low.get(i)) { const part = []; let j; do { j = stack.pop(); on.delete(j); part.push(j); } while (j !== i); parts.push(part); }
  })(0);
  // the growth factor of each part: the largest eigenvalue of its table of steps (a single state counts only with a loop)
  const factors = parts.map(part => {
    if (part.length === 1 && !next(part[0]).includes(part[0])) return 0;
    const place = new Map(part.map((s, i) => [s, i])); let v = part.map(() => 1), factor = 1;
    for (let step = 0; step < 5000; step++) {
      const w = part.map((s, i) => v[i] + next(s).reduce((sum, j) => sum + (place.has(j) ? v[place.get(j)] : 0), 0)), norm = Math.max(...w), scaled = w.map(x => x / norm);
      const error = Math.max(...scaled.map((x, i) => Math.abs(x - v[i])));
      v = scaled; factor = norm - 1; if (error < 1e-13) break;
    }
    return factor;
  });
  const factor = Math.max(...factors);
  if (factor <= 0) return null;
  const top = parts.filter((_, k) => Math.abs(factors[k] - factor) < 1e-7), owner = new Map();
  top.forEach((part, k) => part.forEach(s => owner.set(s, k)));
  // is there a path from one of the largest parts to another?
  let chained = false;
  top.forEach((part, k) => {
    const seen = new Set(part), queue = [...part];
    while (queue.length && !chained) for (const j of next(queue.pop())) { if (owner.has(j) && owner.get(j) !== k) { chained = true; break; } if (!seen.has(j)) { seen.add(j); queue.push(j); } }
  });
  return {finite: !chained, parts: top.length, factor};
}
