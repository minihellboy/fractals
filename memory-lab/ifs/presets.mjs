// Classic iterated function systems. A map is [a, b, c, d, e, f]: (x, y) ↦ (ax + by + e, cx + dy + f).
const scaleTo = (r, [x, y]) => [r, 0, 0, r, x, y];
// Scale by r and rotate by `degrees` about the origin, then translate.
const spin = (r, degrees, [x, y] = [0, 0]) => { const t = degrees * Math.PI / 180, c = r * Math.cos(t), s = r * Math.sin(t); return [c, -s, s, c, x, y]; };
// The same, but leaving the point `centre` where it is.
const spinAbout = (r, degrees, [px, py]) => { const m = spin(r, degrees); return [m[0], m[1], m[2], m[3], px - m[0] * px - m[1] * py, py - m[2] * px - m[3] * py]; };

// Four maps of ratio r, each fixing one corner of the unit square. r = ½ tiles the square exactly.
export const cornerDust = r => [[0, 0], [1, 0], [0, 1], [1, 1]].map(([x, y]) => scaleTo(r, [(1 - r) * x, (1 - r) * y]));

// Five copies fixing the corners of a regular pentagon and one in the middle, turned by a half-turn.
// The ratio 1/(1 + φ) is the one at which neighbouring copies touch.
function pentaflake() {
  const r = (3 - Math.sqrt(5)) / 2, c = [.5, .5];
  const corners = Array.from({length: 5}, (_, k) => { const a = (90 + 72 * k) * Math.PI / 180; return [c[0] + .5 * Math.cos(a), c[1] + .5 * Math.sin(a)]; });
  return [...corners.map(([x, y]) => scaleTo(r, [(1 - r) * x, (1 - r) * y])), [-r, 0, 0, -r, (1 + r) * c[0], (1 + r) * c[1]]];
}

export const presets = [
  {id: 'contraction', name: 'One contraction', subtitle: 'Every orbit ends at one point', note: 'One map has one fixed point. That point is the whole attractor.',
    maps: [spinAbout(.8, 40, [.5, .5])]},
  {id: 'gasket', name: 'Sierpiński gasket', subtitle: 'Three maps of ratio ½', note: 'Three half-size copies of itself, one at each corner.',
    maps: [scaleTo(.5, [0, 0]), scaleTo(.5, [.5, 0]), scaleTo(.5, [.25, .5])]},
  {id: 'dust', name: 'Cantor dust', subtitle: 'Four corners, ratio ⅓', note: 'Four copies that never touch. The set falls apart into single points.',
    maps: cornerDust(1 / 3)},
  {id: 'carpet', name: 'Sierpiński carpet', subtitle: 'Eight maps of ratio ⅓', note: 'A 3 × 3 grid with the centre removed, at every scale.',
    maps: [[0, 0], [1, 0], [2, 0], [0, 1], [2, 1], [0, 2], [1, 2], [2, 2]].map(([i, j]) => scaleTo(1 / 3, [i / 3, j / 3]))},
  {id: 'koch', name: 'Koch curve', subtitle: 'Four maps, two of them turned', note: 'A curve of infinite length, made of four copies of itself at ⅓ of the size.',
    maps: [scaleTo(1 / 3, [0, 0]), spin(1 / 3, 60, [1 / 3, 0]), spin(1 / 3, -60, [.5, Math.sqrt(3) / 6]), scaleTo(1 / 3, [2 / 3, 0])]},
  {id: 'dragon', name: 'Heighway dragon', subtitle: 'Two maps of ratio 1/\u2060√2', note: 'Two turned copies that fit together and fill a region. The dimension is 2.',
    maps: [spin(Math.SQRT1_2, 45), spin(Math.SQRT1_2, 135, [1, 0])]},
  {id: 'fern', name: 'Barnsley fern', subtitle: 'Four affine maps, 24 numbers', note: 'A stem, the fern minus its lowest leaflets, and two leaflets.',
    maps: [[0, 0, 0, .16, 0, 0], [.85, .04, -.04, .85, 0, 1.6], [.2, -.26, .23, .22, 0, 1.6], [-.15, .28, .26, .24, 0, .44]]},
  {id: 'vicsek', name: 'Vicsek cross', subtitle: 'Five maps of ratio ⅓', note: 'Four corners and the centre: a cross made of crosses.',
    maps: [[0, 0], [2, 0], [1, 1], [0, 2], [2, 2]].map(([i, j]) => scaleTo(1 / 3, [i / 3, j / 3]))},
  {id: 'pentaflake', name: 'Pentaflake', subtitle: 'Six maps of ratio 1/(1 + φ)', note: 'Five copies at the corners of a pentagon and a sixth in the middle, upside down.',
    maps: pentaflake()},
  {id: 'levy', name: 'Lévy C curve', subtitle: 'Two maps, turned ±45°', note: 'Two copies at right angles. The curve covers a region of positive area.',
    maps: [spin(Math.SQRT1_2, 45), spin(Math.SQRT1_2, -45, [.5, .5])]},
  {id: 'tree', name: 'A tree', subtitle: 'A trunk and three boughs', note: 'One map flattens the tree onto its trunk. Three maps send it onto its boughs.',
    maps: [[.05, 0, 0, .44, 0, 0], spin(.6, 34, [0, .4]), spin(.56, -38, [0, .4]), spin(.5, 4, [0, .52])]},
  {id: 'square', name: 'The square', subtitle: 'Four maps of ratio ½', note: 'Four half-size copies tile the square. The next topic starts here.',
    maps: cornerDust(.5)}
];
