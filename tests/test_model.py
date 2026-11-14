import json
import math
import subprocess
import unittest
from fractals.model import ROOT, PRESETS, MemorySystem, address_bounds


class ModelTests(unittest.TestCase):
    def test_address_composition(self):
        self.assertEqual(address_bounds("123"), (.25, .125, .125))

    def test_exact_growth(self):
        system = MemorySystem(["41"])
        self.assertEqual(system.counts(5), [1, 4, 15, 56, 209, 780])
        self.assertAlmostEqual(system.growth, 2 + math.sqrt(3))
        self.assertAlmostEqual(system.dimension, 1.8999686269529916)

    def test_browser_and_film_models_agree(self):
        js = """
import {automaton,counts,spectralRadius,raster} from './memory-lab/engine.mjs';
import {readFileSync} from 'node:fs';
const presets=JSON.parse(readFileSync('./memory-lab/presets.json'));
console.log(JSON.stringify(presets.map(p=>{const m=automaton(p.forbidden),r=raster(m,6);return {id:p.id,counts:counts(m,9),growth:spectralRadius(m),pixels:[...r.pixels]}})));
"""
        browser = json.loads(subprocess.check_output(["node", "--input-type=module", "-e", js], cwd=ROOT))
        for p, b in zip(PRESETS, browser):
            with self.subTest(preset=p["id"]):
                system = MemorySystem(p["forbidden"])
                self.assertEqual(system.counts(9), b["counts"])
                self.assertAlmostEqual(system.growth, b["growth"], places=8)
                self.assertEqual(system.raster(6).ravel().tolist(), b["pixels"])

    def test_empty_limit(self):
        system = MemorySystem(["1", "2", "3", "4"])
        self.assertIsNone(system.dimension)
        self.assertEqual(int(system.raster(5).sum()), 0)


if __name__ == "__main__":
    unittest.main()
