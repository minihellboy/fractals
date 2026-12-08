// Classic systems in space. A map is [a11 … a33, t1, t2, t3]: x ↦ A·x + t. Everything lives in the unit cube.
// A scaling by r that leaves the point v where it is: x ↦ r·x + (1 − r)·v.
const toward = (r, [x, y, z]) => [r, 0, 0, 0, r, 0, 0, 0, r, (1 - r) * x, (1 - r) * y, (1 - r) * z];
// The subcube of side r whose lower corner is at c.
const cell = (r, [x, y, z]) => [r, 0, 0, 0, r, 0, 0, 0, r, x, y, z];
const grid = n => Array.from({length: n ** 3}, (_, k) => [k % n, Math.floor(k / n) % n, Math.floor(k / n / n)]);
const corners = grid(2);
// Eight maps of ratio r, each fixing one corner of the cube. r = ⅓ is the Cantor dust, r = ½ the cube itself.
export const cornerDust3 = r => corners.map(c => toward(r, c));

// A regular tetrahedron whose six edges are face diagonals of the cube.
export const tetraVertices = [[0, 0, 0], [1, 1, 0], [1, 0, 1], [0, 1, 1]];
const octaVertices = [[1, .5, .5], [0, .5, .5], [.5, 1, .5], [.5, 0, .5], [.5, .5, 1], [.5, .5, 0]];
const pyramidVertices = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [1, 1, 0], [.5, .5, Math.SQRT1_2]];

// Rotation about the z axis by `turn` degrees after a tilt about the y axis by `lean` degrees, scaled by r.
function branch(r, lean, turn, [x, y, z]) {
  const a = lean * Math.PI / 180, b = turn * Math.PI / 180, ca = Math.cos(a), sa = Math.sin(a), cb = Math.cos(b), sb = Math.sin(b);
  // Rz(b) · Ry(a)
  return [r * cb * ca, -r * sb, r * cb * sa, r * sb * ca, r * cb, r * sb * sa, -r * sa, 0, r * ca, x, y, z];
}

export const presets = [
  {id: 'tetra', name: 'Sierpiński tetrahedron', subtitle: 'Four maps of ratio ½', solid: 'tetra', levels: 10,
    note: 'Four half-size copies, one in each corner. The dimension is exactly 2.',
    maps: tetraVertices.map(v => toward(.5, v))},
  {id: 'menger', name: 'Menger sponge', subtitle: 'Twenty maps of ratio ⅓', solid: 'menger', levels: 6, box: true,
    note: 'Twenty cubes out of twenty-seven are kept, at every scale.',
    maps: grid(3).filter(c => c.filter(v => v === 1).length <= 1).map(c => cell(1 / 3, c.map(v => v / 3)))},
  {id: 'dust', name: 'Cantor dust', subtitle: 'Eight corners, ratio ⅓', box: true,
    note: 'Eight copies that never touch. The set falls apart into single points.',
    maps: cornerDust3(1 / 3)},
  {id: 'cross', name: 'Vicsek fractal in space', subtitle: 'Seven maps of ratio ⅓', box: true,
    note: 'The centre cube and its six neighbours are kept, at every scale.',
    maps: [[1, 1, 1], [0, 1, 1], [2, 1, 1], [1, 0, 1], [1, 2, 1], [1, 1, 0], [1, 1, 2]].map(c => cell(1 / 3, c.map(v => v / 3)))},
  {id: 'pyramid', name: 'Square pyramid', subtitle: 'Five maps of ratio ½',
    note: 'Four half-size copies on the square base and one at the top.',
    maps: pyramidVertices.map(v => toward(.5, v))},
  {id: 'octa', name: 'Octahedron flake', subtitle: 'Six maps of ratio ½',
    note: 'Six half-size octahedra, one at each corner.',
    maps: octaVertices.map(v => toward(.5, v))},
  {id: 'cube', name: 'The cube', subtitle: 'Eight maps of ratio ½', box: true,
    note: 'Eight half-size copies fill the cube. Nothing is missing.',
    maps: cornerDust3(.5)},
  {id: 'tree', name: 'A tree', subtitle: 'Five affine maps, not similarities', fit: true,
    note: 'One map flattens the tree into its trunk, so Moran\'s equation does not apply.',
    maps: [
      [.03, 0, 0, 0, .03, 0, 0, 0, .36, .5 - .03 * .5, .5 - .03 * .5, 0],
      ...[0, 1, 2].map(k => branch(.46, 52, 120 * k + 15, [.5, .5, .3])),
      branch(.66, 5, 47, [.5, .5, .36])
    ].map((m, i) => i === 0 ? m : recentre(m))},
  {id: 'bulb', name: 'Mandelbulb', subtitle: 'Not an IFS: xⁿ + c', solid: 'bulb', levels: 14, maps: [],
    note: 'An expanding rule in spherical coordinates, drawn with a distance estimate.'},
  {id: 'quat', name: 'Quaternion Julia', subtitle: '4D slice: q² + c in ℍ', solid: 'quat', levels: 16, maps: [],
    note: 'A 3D hyperplane slice of a 4D Julia set in Hamilton’s quaternions ℍ.'}
];
// A branch map is written for a tree rooted at the origin; the tree in the cube is rooted at (½, ½, 0).
function recentre(m) {
  const root = [.5, .5, 0], out = [...m];
  for (let i = 0; i < 3; i++) out[9 + i] = m[9 + i] - (m[3 * i] * root[0] + m[3 * i + 1] * root[1] + m[3 * i + 2] * root[2]);
  return out;
}
