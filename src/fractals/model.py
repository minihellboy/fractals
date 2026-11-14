"""Finite-state mathematics shared by the Manim renderer and parity checks.

Words are spatial addresses: T_a1 o T_a2 o ... . Chronological execution reverses
this order. The browser implements the same model; presets live in one JSON file.
"""
from __future__ import annotations

import json
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parents[2]
PRESETS = json.loads((ROOT / "memory-lab" / "presets.json").read_text())


def address_bounds(word: str) -> tuple[float, float, float]:
    x = y = 0.0
    size = 1.0
    for digit in word:
        size /= 2
        k = int(digit) - 1
        x += (k % 2) * size
        y += (k // 2) * size
    return x, y, size


class MemorySystem:
    def __init__(self, forbidden: list[str]):
        self.rules = sorted(set(forbidden))
        if any(not w or len(w) > 6 or any(d not in "1234" for d in w) for w in self.rules):
            raise ValueError("Forbidden words must have 1–6 digits from 1 to 4")
        states = [""]
        for word in self.rules:
            for k in range(1, len(word)):
                prefix = word[:k]
                if prefix not in states and not self.violation(prefix):
                    states.append(prefix)
        self.states = states
        self.transitions = []
        for s in states:
            row = []
            for digit in "1234":
                word = s + digit
                if any(word.endswith(rule) for rule in self.rules):
                    row.append(-1)
                else:
                    suffix = max((p for p in states if word.endswith(p)), key=len)
                    row.append(states.index(suffix))
            self.transitions.append(row)
        self.live = [True] * len(states)
        while True:
            updated = [old and any(j >= 0 and self.live[j] for j in row)
                       for old, row in zip(self.live, self.transitions)]
            if updated == self.live:
                break
            self.live = updated

    def violation(self, word: str) -> str | None:
        for end in range(1, len(word) + 1):
            for rule in self.rules:
                if word[:end].endswith(rule):
                    return rule
        return None

    def counts(self, depth: int = 12) -> list[int]:
        v = [int(i == 0 and self.live[0]) for i in range(len(self.states))]
        out = [v[0]]
        for _ in range(depth):
            nxt = [0] * len(v)
            for i, row in enumerate(self.transitions):
                for j in row:
                    if j >= 0 and self.live[j]:
                        nxt[j] += v[i]
            v = nxt
            out.append(sum(v))
        return out

    @property
    def growth(self) -> float:
        if not self.live[0]:
            return 0.0
        matrix = np.zeros((len(self.states), len(self.states)))
        for i, row in enumerate(self.transitions):
            if self.live[i]:
                for j in row:
                    if j >= 0 and self.live[j]:
                        matrix[i, j] += 1
        return float(max(abs(np.linalg.eigvals(matrix))))

    @property
    def dimension(self) -> float | None:
        return float(np.log2(self.growth)) if self.growth else None

    def raster(self, depth: int) -> np.ndarray:
        side = 2 ** depth
        pixels = np.zeros((side, side), dtype=np.uint8)
        if not self.live[0]:
            return pixels

        def walk(state: int, level: int, x: int, y: int):
            if level == depth:
                pixels[side - 1 - y, x] = 1
                return
            for k, nxt in enumerate(self.transitions[state]):
                if nxt >= 0 and self.live[nxt]:
                    walk(nxt, level + 1, x * 2 + k % 2, y * 2 + k // 2)

        walk(0, 0, 0, 0)
        return pixels

    def image(self, depth: int) -> np.ndarray:
        mask = self.raster(depth).astype(bool)
        side = len(mask)
        yy, xx = np.mgrid[0:side, 0:side]
        u, v = xx / side, 1 - yy / side
        image = np.zeros((side, side, 4), dtype=np.uint8)
        image[..., 0] = np.where(mask, 42 + 22 * u + 10 * v, 255)
        image[..., 1] = np.where(mask, 78 + 32 * u + 12 * v, 254)
        image[..., 2] = np.where(mask, 139 + 40 * u + 8 * v, 250)
        image[..., 3] = 255
        return image


def preset(name: str) -> MemorySystem:
    return MemorySystem(next(p["forbidden"] for p in PRESETS if p["id"] == name))
