#!/usr/bin/env python3
"""Idea 2, real data. How many scales do token embeddings have, and what do neighbour estimates do?

Reads the token embedding table of language models that are already in the local cache
(no download, no network). For random base tokens it sorts the distances to all other tokens and
reports:
  * the range of scales: log2(T_k / T_1) for the k-th nearest neighbour (in octaves),
  * the maximum likelihood estimate of the local dimension from the k nearest neighbours,
  * the two-scale exponent log(k2 / k1) / log(T_k2 / T_k1) between neighbour ranks.
Controls with the same number of points: a Gaussian cloud of the same dimension, and a cube of
dimension 10 inside the same space.

Usage: python3 embedding_scales.py <file.safetensors> [more files]
"""
import sys
import numpy as np
import torch
from safetensors import safe_open

KS = [10, 30, 100, 300, 1000, 3000, 10000]


def load_table(path):
    with safe_open(path, framework="pt") as f:
        best = None
        for k in f.keys():
            if "embed" in k.lower() and "position" not in k.lower():
                sl = f.get_slice(k); shp = sl.get_shape()
                if len(shp) == 2 and shp[0] >= 20000 and (best is None or shp[0] > best[1][0]):
                    best = (k, shp)
        t = f.get_tensor(best[0]).float()
    return best[0], t


def stats(E, name, dev, n_base=400, seed=0):
    n, d = E.shape
    g = torch.Generator().manual_seed(seed)
    idx = torch.randperm(n, generator=g)[:n_base]
    E = E.to(dev)
    D = torch.cdist(E[idx], E)                       # n_base x n
    D, _ = torch.sort(D, dim=1)
    D = D[:, 1:]                                     # drop the point itself
    D = D[D[:, 0] > 0]                               # drop base points with an exact copy
    T = D.double().cpu().numpy()
    ks = [k for k in KS if k < n - 1]
    print(f"\n{name}: {n} points, dimension {d}, {T.shape[0]} base points")
    oct_ = np.log2(T[:, [k - 1 for k in ks]] / T[:, [0]])
    print("  k                 " + " ".join(f"{k:>7d}" for k in ks) + "     all")
    print("  octaves T_k/T_1   " + " ".join(f"{np.median(oct_[:, i]):7.2f}" for i in range(len(ks)))
          + f" {np.median(np.log2(T[:, -1] / T[:, 0])):7.2f}")
    mle = []
    for k in ks:
        t = T[:, :k]
        mle.append((k - 1) / np.sum(np.log(t[:, -1:] / t[:, :-1]), axis=1))
    print("  estimate, median  " + " ".join(f"{np.median(m):7.1f}" for m in mle))
    print("  estimate, 25 %    " + " ".join(f"{np.percentile(m, 25):7.1f}" for m in mle))
    print("  estimate, 75 %    " + " ".join(f"{np.percentile(m, 75):7.1f}" for m in mle))
    two = []
    for a, b in zip(ks[:-1], ks[1:]):
        two.append(np.log(b / a) / np.log(T[:, b - 1] / T[:, a - 1]))
    print("  two-scale exponent between ranks: "
          + "  ".join(f"{a}-{b}: {np.median(t):.1f}" for (a, b), t in zip(zip(ks[:-1], ks[1:]), two)))


def main():
    dev = "cuda" if torch.cuda.is_available() else "cpu"
    for path in sys.argv[1:]:
        key, E = load_table(path)
        label = path.split("models--")[-1].split("/")[0]
        stats(E, f"{label} [{key}]", dev)
        En = E / E.norm(dim=1, keepdim=True).clamp_min(1e-12)
        stats(En, f"{label}, rows scaled to length 1", dev)
        n, d = E.shape
        g = torch.Generator().manual_seed(1)
        stats(torch.randn(n, d, generator=g) / d ** 0.5, f"control: Gaussian cloud, same size", dev)
        cube = torch.zeros(n, d); cube[:, :10] = torch.rand(n, 10, generator=g)
        stats(cube, f"control: cube of dimension 10, same size", dev)


if __name__ == "__main__":
    sys.exit(main())
