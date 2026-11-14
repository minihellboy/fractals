// Classic parameters c for z ↦ z² + c. Values that have a defining property are computed from it, not typed in.
import {cardioid, centre, polar} from './engine.mjs';

const turn = t => polar(1, 2 * Math.PI * t);
// The centre of the bulb attached to the main cardioid where the multiplier turns by p/q of a full turn: start just inside it.
export const bulbCentre = (p, q) => centre(cardioid(polar(1.12, 2 * Math.PI * p / q)), q);

export const presets = [
  {id: 'circle', name: 'The circle', c: [0, 0], note: 'The map is z ↦ z². Its Julia set is the unit circle. Every other value of c deforms it.'},
  {id: 'spiral', name: 'A spiral sink', c: cardioid(polar(.86, 2 * Math.PI * .29)), note: 'A parameter inside the cardioid. Orbits that start inside the set spiral to one attracting fixed point.'},
  {id: 'basilica', name: 'Basilica', c: [-1, 0], note: 'c = −1. The orbit of 0 alternates between 0 and −1. It has period 2.'},
  {id: 'rabbit', name: 'Douady’s rabbit', c: bulbCentre(1, 3), note: 'The orbit of 0 has period 3. Three ears meet at every pinch point.'},
  {id: 'dendrite', name: 'Dendrite', c: [0, 1], note: 'c = i. The set has no inside: K = J, a curve with branches.'},
  {id: 'cauliflower', name: 'Cauliflower', c: [.25, 0], note: 'c = ¼, the cusp of the cardioid. The fixed point is parabolic: its multiplier is 1.'},
  {id: 'sanmarco', name: 'San Marco', c: [-.75, 0], note: 'c = −¾, where the cardioid touches the disc of period 2.'},
  {id: 'airplane', name: 'Airplane', c: centre([-1.75, 0], 3), note: 'The orbit of 0 has period 3. This c lies on the real axis, in a small copy of M.'},
  {id: 'siegel', name: 'Siegel disc', c: cardioid(turn((Math.sqrt(5) - 1) / 2)), note: 'A neutral fixed point: its multiplier turns by the golden mean and does not scale. Nearby orbits circle it for ever.'},
  {id: 'kink', name: 'Period 4', c: bulbCentre(1, 4), note: 'The centre of the bulb at a quarter turn. The orbit of 0 has period 4.'},
  {id: 'dust', name: 'Cantor dust', c: [.3, .6], note: 'A parameter outside M. The orbit of 0 escapes, and J falls apart into dust.'},
  {id: 'filigree', name: 'Thin dust', c: [-.76, .12], note: 'A parameter just outside M, in the valley between the cardioid and the disc of period 2.'}
];
