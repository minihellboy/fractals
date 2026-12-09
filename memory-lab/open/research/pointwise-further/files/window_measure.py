#!/usr/bin/env python3
"""Idea 3. The measure of the lower bound in Theorem 3.1 of the research note, by simulation.

Digits 0, 1. Bernoulli weights p = (0.8, 0.2), so g = -log2 p. Windows (K_j, K_j / theta0] with
theta0 = 1/2 carry the law q = (0.3, 0.7); all other digits are uniform.
Predictions for a typical point of this measure:
  largest window mean for the ratio theta:  alpha                       if theta >= theta0,
                                            alpha0 + (alpha - alpha0)(1 - theta0)/(1 - theta)  else;
  least value of -log2 mu(cylinder of length n) / n:  theta0 + (1 - theta0) h(q)/log 2.
"""
import numpy as np


def main():
    rng = np.random.default_rng(3)
    p = np.array([0.8, 0.2]); q = np.array([0.3, 0.7]); theta0 = 0.5
    g = -np.log2(p)
    alpha0 = g.mean(); alpha = float(q @ g); f = float(-(q * np.log2(q)).sum())
    Ks = [2_000, 200_000, 20_000_000]
    n = int(Ks[-1] / theta0 * 1.5)
    inside = np.zeros(n + 1, dtype=bool)
    for K in Ks:
        inside[K + 1:int(K / theta0) + 1] = True
    x = np.where(inside, rng.random(n + 1) < q[1], rng.random(n + 1) < 0.5).astype(np.int8)
    x[0] = 0
    S = np.concatenate([[0.0], np.cumsum(g[x[1:]])])                      # S[l] = g(x_1) + ... + g(x_l)
    logmu = np.where(inside[1:], -np.log2(q[x[1:]]), 1.0)
    M = np.concatenate([[0.0], np.cumsum(logmu)])
    print(f"alpha0 = {alpha0:.4f}, alpha = {alpha:.4f}, f(alpha) = {f:.4f}")
    for theta in (0.3, 0.4, 0.5, 0.6, 0.8):
        K = np.arange(Ks[-1] // 20, int(n * theta) - 1)
        K2 = np.ceil(K / theta).astype(np.int64)
        A = (S[K2] - S[K]) / (K2 - K)
        pred = alpha if theta >= theta0 else alpha0 + (alpha - alpha0) * (1 - theta0) / (1 - theta)
        print(f"theta = {theta}: largest window mean {A.max():.4f}   predicted {pred:.4f}")
    nn = np.arange(Ks[-1] // 20, n + 1)
    print(f"least -log2 mu / n: {(M[nn] / nn).min():.4f}   predicted {theta0 + (1 - theta0) * f:.4f}")


if __name__ == "__main__":
    main()
