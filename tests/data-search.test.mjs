// Exhibit "Finding the nearest point": the hierarchy of nets and the exact search.
//   node --test tests/data-search.test.mjs
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {SETS, sample, distanceTo, bruteNearest, buildNets, buildNetsSteps, netSize, netPoints, nearest, meanCost, sampleQueries, netDimension} from '../memory-lab/data/engine-search.mjs';
import {seededRandom} from '../memory-lab/engine.mjs';

const between = (a, b, dim, points) => { let s = 0; for (let k = 0; k < dim; k++) s += (points[a * dim + k] - points[b * dim + k]) ** 2; return Math.sqrt(s); };
const point = (points, dim, p) => Array.from(points.subarray(p * dim, p * dim + dim));
// The figure shows these sets at these sizes. They are built once for all tests.
const SHOWN = {circle: 8000, gasket: 8000, square: 8000, cube: 4000}, shown = {};
const full = kind => shown[kind] ||= (points => ({points, dim: SETS[kind].dim, n: SHOWN[kind], nets: buildNets(points, SETS[kind].dim)}))(sample(kind, SHOWN[kind], 1));

test('the samples lie on the sets that they are named after, and a seed repeats them', () => {
  const circle = sample('circle', 500, 3), gasket = sample('gasket', 3000, 3), cube = sample('cube', 400, 3);
  assert.deepEqual(sample('gasket', 3000, 3), gasket); assert.notDeepEqual(sample('gasket', 3000, 4), gasket);
  for (let p = 0; p < 500; p++) assert.ok(Math.abs(Math.hypot(circle[2 * p] - .5, circle[2 * p + 1] - .5) - .4) < 1e-12);
  // The gasket is the triangle without its open middle triangle, and the same holds in each of its three parts.
  const h = Math.sqrt(3) / 2, y0 = .067;
  for (let p = 0; p < 3000; p++) {
    let x = gasket[2 * p], y = (gasket[2 * p + 1] - y0) / h;   // y is now the height as a share of the height of the triangle
    for (let depth = 0; depth < 6; depth++) {
      const left = x - y / 2, right = 1 - x - y / 2;            // the three barycentric coordinates are left, right and y
      assert.ok(left > -1e-9 && right > -1e-9 && y > -1e-9, 'inside the triangle');
      assert.ok(Math.max(left, right, y) >= .5 - 1e-9, `point ${p} is in the hole of depth ${depth}`);
      if (y >= .5) { x = 2 * x - .5; y = 2 * y - 1; } else if (right >= .5) { x = 2 * x; y = 2 * y; } else { x = 2 * x - 1; y = 2 * y; }
    }
  }
  assert.equal(cube.length, 400 * 8); assert.ok(cube.every(v => v >= 0 && v < 1));
});

test('every level is a net: its points are more than the radius apart and every point is within the radius of one of them', () => {
  for (const [kind, n] of [['line', 1500], ['circle', 1500], ['gasket', 2000], ['square', 2000], ['cube', 700]]) {
    const dim = SETS[kind].dim, points = sample(kind, n, 2), nets = buildNets(points, dim), d = (a, b) => between(a, b, dim, points);
    assert.equal(nets.sizes.length, nets.top - nets.bottom + 1); assert.equal(nets.sizes[0], 1); assert.equal(nets.sizes.at(-1), n, 'the last net is the whole set');
    assert.deepEqual([...nets.order].sort((a, b) => a - b), Array.from({length: n}, (_, k) => k), 'the order lists every point once');
    for (let i = nets.top; i >= nets.bottom; i--) {
      const r = 2 ** i, net = netPoints(nets, i);
      assert.equal(net.length, netSize(nets, i));
      // nested: the net of level i is the set of points whose own level is at least i
      for (const p of net) assert.ok(nets.level[p] >= i);
      assert.equal(net.length, nets.level.reduce((a, l) => a + (l >= i), 0));
      // separation, by all pairs
      for (let a = 0; a < net.length; a++) for (let b = a + 1; b < net.length; b++) assert.ok(d(net[a], net[b]) > r, `${kind}: two net points of level ${i} are within the radius`);
      // covering, by a full scan
      for (let p = 0; p < n; p++) { let near = Infinity; for (const q of net) near = Math.min(near, d(p, q)); assert.ok(near <= r, `${kind}: point ${p} is ${near} from the net of level ${i}, radius ${r}`); }
    }
  }
});

test('the links make a cover tree: one parent in the net above, within its radius, and every point below a net point within twice the radius', () => {
  for (const [kind, n] of [['circle', 1500], ['gasket', 2000], ['square', 2000], ['cube', 700]]) {
    const dim = SETS[kind].dim, points = sample(kind, n, 5), nets = buildNets(points, dim), d = (a, b) => between(a, b, dim, points);
    assert.equal(nets.parent[0], -1); assert.equal(nets.level[0], nets.top);
    const listed = new Int32Array(n);
    for (let u = 0; u < n; u++) for (let k = nets.kidStart[u]; k < nets.kidStart[u + 1]; k++) {
      const v = nets.kids[k]; listed[v]++;
      assert.equal(nets.parent[v], u);
      if (k > nets.kidStart[u]) assert.ok(nets.level[nets.kids[k - 1]] >= nets.level[v], 'children are listed from coarse to fine');
    }
    for (let p = 1; p < n; p++) {
      const u = nets.parent[p];
      assert.equal(listed[p], 1); assert.ok(nets.level[u] > nets.level[p], 'the parent is in the net of the level above');
      assert.ok(d(p, u) <= 2 ** (nets.level[p] + 1), 'the parent is within the radius of its level');
      // Walk up. When the walk enters the ancestor a from its child c, a stands for p at the levels above that of c.
      for (let c = p, a = u; a >= 0; c = a, a = nets.parent[a]) assert.ok(d(p, a) < 2 * 2 ** (nets.level[c] + 1), 'a point below a net point is within twice the radius');
    }
  }
});

test('the search returns the exact nearest point: 10,000 queries against a full scan', () => {
  let asked = 0;
  for (const kind of Object.keys(SHOWN)) {
    const {points, dim, n, nets} = full(kind), random = seededRandom(31);
    const queries = [
      ...Array.from({length: 1200}, () => Array.from({length: dim}, () => 1.3 * random() - .15)),   // anywhere in and around the picture
      ...sampleQueries(kind, 1000, 9),                                                               // new points of the same set
      ...Array.from({length: 250}, () => point(points, dim, Math.floor(n * random()))),              // points of the set itself
      Array(dim).fill(.5), Array(dim).fill(0), Array(dim).fill(1), Array(dim).fill(40)               // the centre, two corners, and far away
    ];
    for (const q of queries) {
      const found = nearest(nets, q), scan = bruteNearest(points, dim, q);
      assert.equal(found.distance, scan.distance, `${kind}: the search found ${found.distance}, the scan ${scan.distance}`);
      assert.equal(distanceTo(points, dim, found.index, q), scan.distance);
      assert.ok(found.computed >= 1 && found.computed <= n, 'no distance is computed twice');
      asked++;
    }
    for (let k = 0; k < 250; k++) { const p = Math.floor(n * random()); assert.equal(nearest(nets, point(points, dim, p)).index, p, 'a point of the set is its own nearest point'); }
  }
  assert.ok(asked >= 9800);
});

test('the trace of a search: each distance is computed once, the candidates are within the limit, and the nearest point is never dropped', () => {
  for (const kind of ['gasket', 'cube']) {
    const {points, dim, nets} = full(kind);
    for (const q of sampleQueries(kind, 40, 12)) {
      const found = nearest(nets, q, true), scan = bruteNearest(points, dim, q), seen = new Set();
      assert.equal(found.steps.length, nets.top - nets.bottom + 1); assert.deepEqual(found.steps[0].examined, [0]);
      let count = 0, best = Infinity;
      found.steps.forEach((step, k) => {
        assert.equal(step.level, nets.top - k); assert.equal(step.radius, 2 ** step.level);
        for (const p of step.examined) { assert.ok(!seen.has(p)); seen.add(p); assert.equal(nets.level[p], step.level, 'a point is examined at its own level'); best = Math.min(best, distanceTo(points, dim, p, q)); }
        count += step.examined.length;
        assert.equal(step.computed, count); assert.equal(step.best, best); assert.equal(step.limit, best + 2 * step.radius);
        for (const p of step.kept) { assert.ok(seen.has(p)); assert.ok(distanceTo(points, dim, p, q) <= step.limit); }
        assert.ok(step.kept.includes(step.bestIndex));
        // the net point of this level that stands above the true nearest point is among the candidates
        let a = scan.index; while (nets.level[a] < step.level) a = nets.parent[a];
        assert.ok(step.kept.includes(a), 'the nearest point is still below a candidate');
      });
      assert.equal(found.computed, count); assert.equal(found.steps.at(-1).bestIndex, scan.index);
    }
  }
});

test('low dimension: the search computes far fewer than n distances, and the number grows slowly with n', () => {
  const mean = {}, small = {};
  for (const kind of ['circle', 'gasket', 'square']) {
    const {points, dim, n, nets} = full(kind), queries = sampleQueries(kind, 300);
    mean[kind] = meanCost(nets, queries); small[kind] = meanCost(buildNets(points.subarray(0, 1000 * dim), dim), queries);
  }
  assert.ok(mean.circle < 8000 / 150, `circle ${mean.circle}`); assert.ok(mean.gasket < 8000 / 70, `gasket ${mean.gasket}`); assert.ok(mean.square < 8000 / 45, `square ${mean.square}`);
  // the cost rises with the dimension of the set
  assert.ok(mean.circle < mean.gasket && mean.gasket < mean.square);
  // eight times as many points cost less than twice as many distances
  for (const kind of ['circle', 'gasket', 'square']) assert.ok(mean[kind] < 1.8 * small[kind] && mean[kind] > small[kind], `${kind}: ${small[kind]} for 1,000 points, ${mean[kind]} for 8,000`);
});

test('the candidates of a level are few when the radius is at least the nearest distance: the packing bound in the plane', () => {
  // Points more than r apart within 5r of the query have disjoint discs of radius r/2 inside a disc of radius 5.5r. So there are at most 11² = 121.
  for (const kind of ['circle', 'gasket', 'square']) {
    const {nets} = full(kind), random = seededRandom(8); let most = 0;
    for (const q of [...sampleQueries(kind, 300, 21), ...Array.from({length: 300}, () => [random(), random()])]) {
      const found = nearest(nets, q, true);
      for (const step of found.steps) if (step.radius >= found.distance) { assert.ok(step.limit <= 5 * step.radius); assert.ok(step.kept.length <= 121); most = Math.max(most, step.kept.length); }
    }
    assert.ok(most <= 40, `${kind}: at most ${most} candidates at such a level`);
  }
});

test('eight dimensions: the search computes most of the distances, and the number grows almost like n', () => {
  const {points, dim, n, nets} = full('cube'), queries = sampleQueries('cube', 300), mean = meanCost(nets, queries);
  assert.ok(mean > .8 * n && mean <= n, `cube ${mean} of ${n}`);
  const small = meanCost(buildNets(points.subarray(0, 500 * dim), dim), queries);
  assert.ok(mean > 6 * small, `${small} for 500 points, ${mean} for 4,000`);
  // A typical point is less than four times as far from the query as the nearest point. In the square it is more than a hundred times as far.
  const ratio = kind => {
    const s = full(kind), qs = sampleQueries(kind, 200); let sum = 0;
    for (const q of qs) { const ds = Float64Array.from({length: s.n}, (_, p) => distanceTo(s.points, s.dim, p, q)).sort(); sum += ds[s.n >> 1] / ds[0]; }
    return sum / qs.length;
  };
  const cube = ratio('cube'), square = ratio('square');
  assert.ok(cube > 3 && cube < 4, `cube ${cube}`); assert.ok(square > 100, `square ${square}`);
});

test('only distances count: the gasket placed in eight coordinates gives the same nets and the same searches as in two', () => {
  const {points, n, nets} = full('gasket'), lifted = new Float64Array(8 * n).fill(.5);
  // the two coordinates of the gasket go to the coordinates 3 and 6; the other six are equal for all points
  for (let p = 0; p < n; p++) { lifted[8 * p + 3] = points[2 * p]; lifted[8 * p + 6] = points[2 * p + 1]; }
  const high = buildNets(lifted, 8);
  assert.deepEqual(high.sizes, nets.sizes); assert.deepEqual(high.order, nets.order); assert.deepEqual(high.parent, nets.parent);
  for (const q of sampleQueries('gasket', 200, 5)) {
    const up = Array(8).fill(.5); up[3] = q[0]; up[6] = q[1];
    const a = nearest(nets, q), b = nearest(high, up);
    assert.equal(b.index, a.index); assert.equal(b.computed, a.computed); assert.ok(Math.abs(b.distance - a.distance) < 1e-12);
  }
  assert.equal(netDimension(high).dimension, netDimension(nets).dimension);
});

test('a query at the centre of the circle: every point is a candidate, the search computes all n distances and is still exact', () => {
  const {points, dim, n, nets} = full('circle'), found = nearest(nets, [.5, .5], true), scan = bruteNearest(points, dim, [.5, .5]);
  assert.equal(found.computed, n); assert.equal(found.distance, scan.distance); assert.equal(found.steps.at(-1).kept.length, n);
  // one hundredth of the width away from the centre the search already drops most points
  const off = nearest(nets, [.51, .5]); assert.ok(off.computed < n / 4, `${off.computed}`);
  // and near the circle it is fast
  assert.ok(nearest(nets, [.9, .5]).computed < 100);
});

test('the growth of the nets gives the dimension: near 1 for a line and a circle, near log 3 / log 2 for the gasket, below 2 for a square', () => {
  const measured = (kind, n, seed) => netDimension(buildNets(sample(kind, n, seed), SETS[kind].dim));
  for (const seed of [1, 2, 3]) {
    const line = measured('line', 8000, seed).dimension, circle = measured('circle', 8000, seed).dimension, gasket = measured('gasket', 8000, seed).dimension, square = measured('square', 8000, seed).dimension;
    assert.ok(Math.abs(line - 1) < .08, `line ${line}`); assert.ok(Math.abs(circle - 1) < .06, `circle ${circle}`);
    assert.ok(Math.abs(gasket - Math.log2(3)) < .16, `gasket ${gasket}`);
    // The value for the square is low by a tenth or more. It stays within 0.3 of 2 and above the value of the gasket.
    assert.ok(square > 1.7 && square < 2 && square > gasket + .15, `square ${square}`);
  }
  // the fit uses only nets of at least 8 points and at most n/8 points, and their sizes rise by about 2^D for each level
  const {dimension, levels} = netDimension(full('square').nets), used = levels.filter(l => l.used);
  assert.ok(used.length >= 4 && used.every(l => l.size >= 8 && l.size <= 1000)); assert.ok(dimension > 1.7 && dimension < 2);
  for (let k = 1; k < used.length; k++) { assert.equal(used[k].level, used[k - 1].level - 1); assert.ok(used[k].size / used[k - 1].size > 3 && used[k].size / used[k - 1].size < 4.2); }
  // The page says: the fit reads low for the sets shown, and 64,000 points give 1.84 for the square.
  assert.ok(netDimension(full('gasket').nets).dimension < Math.log2(3) && netDimension(full('circle').nets).dimension < 1);
  const more = measured('square', 64000, 1).dimension;
  assert.ok(Math.abs(more - 1.84) < .005 && more > dimension + .05, `64,000 points: ${more}, 8,000 points: ${dimension}`);
  // the cube: after three levels nine tenths of the 4,000 points are in the net, and no fit is possible
  const cube = full('cube').nets;
  assert.ok(cube.sizes[3] > .9 * 4000); assert.ok(Number.isNaN(netDimension(cube).dimension));
  // two points: one level, no fit, and the search still works
  const two = buildNets(Float64Array.of(0, 0, 1, 0), 2);
  assert.deepEqual(two.sizes, [1, 2]); assert.equal(nearest(two, [.9, .2]).index, 1); assert.ok(Number.isNaN(netDimension(two).dimension));
});

test('building in steps gives the same hierarchy, and reports its progress', () => {
  const points = sample('square', 3000, 4), whole = buildNets(points, 2), steps = buildNetsSteps(points, 2, {slice: 2000});
  let step, last = 0, count = 0;
  while (!(step = steps.next()).done) { assert.ok(step.value >= last && step.value <= 1); last = step.value; count++; }
  assert.ok(count > 10);
  assert.deepEqual(step.value.order, whole.order); assert.deepEqual(step.value.parent, whole.parent); assert.deepEqual(step.value.sizes, whole.sizes);
  // points that coincide do not stop the construction, and the search still finds a nearest point
  const twice = buildNets(Float64Array.of(.2, .2, .8, .8, .2, .2, .5, .1), 2);
  assert.equal(twice.sizes.at(-1), 4); assert.equal(nearest(twice, [.21, .2]).distance, bruteNearest(twice.points, 2, [.21, .2]).distance);
});
