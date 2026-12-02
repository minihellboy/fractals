"""Replay the dynamic-range failure using an explicitly reconstructed old zero test.

This is not a historical source snapshot. Only the old interval-wide scale is restored
in memory, as recorded by the terminal history of the fix. The on-disk solver is untouched.
Run with: uv run --with mpmath python research/2026-11-15-review/solver_regression.py
"""
from pathlib import Path
import hashlib
import json
import types

ROOT = Path(__file__).resolve().parents[2]
PATH = ROOT / 'scripts/research/carpets/gl.py'
source = PATH.read_text()
local_scale = 'scales = [abs(c0) + sum(abs(cc) * ctx.exp(m * p) for m, cc in rest) for p in pts]'
global_scale = 'gscale = abs(c0) + sum(abs(cc) * max(ctx.exp(m * lo), ctx.exp(m * hi)) for m, cc in rest)'
assert source.count(local_scale) == 1
old = source.replace(local_scale, global_scale).replace('scales[k + 1]', 'gscale').replace('scales[k]', 'gscale')

result = dict(source_sha256=hashlib.sha256(PATH.read_bytes()).hexdigest(),
              equation='exp(2000*t) - 5*exp(1000*t) + 6 = 0 on [0,1]',
              historical_scope='Reconstruction of the old interval-wide tolerance only; not a historical source snapshot')
for label, code in [('reconstructed_old', old), ('current', source)]:
    module = types.ModuleType(label)
    exec(compile(code, str(PATH), 'exec'), module.__dict__)
    ctx = module.MpCtx(80)
    roots = module.expsum_roots(list(map(ctx.num, [6, -5, 1])), list(map(ctx.num, [0, 1000, 2000])),
                                ctx.num(0), ctx.num(1), ctx)
    expected = [ctx.log(ctx.num(2)) / 1000, ctx.log(ctx.num(3)) / 1000]
    result[label] = [str(r) for r in roots]
    if label == 'current':
        assert len(roots) == 2
        assert all(abs(a - b) < ctx.num('1e-70') for a, b in zip(roots, expected))
    else:
        assert roots == [ctx.num(0)]
result['passed'] = True
print(json.dumps(result, indent=2))
