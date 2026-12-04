"""Publish local proof artifacts into the book after a successful exact-source replay.

This copies files only within the repository; it does not deploy or upload anything.
"""
from pathlib import Path
import hashlib
import json
import shutil
import zipfile

ROOT = Path(__file__).resolve().parents[1]
AUDIT = ROOT / 'research/2026-11-15-contributions'
DEST = ROOT / 'memory-lab/open/research/contributions'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


log = (AUDIT / 'lean-replay.log').read_text()
assert 'REPLAY COMPLETE' in log and not any(x in log for x in ['sorryAx', 'error:', 'FAILED'])
replayed = {}
sources = {}
for line in log.splitlines():
    if '  src/' in line:
        expected, name = line.split('  src/')
        # The Lake project's Audit.lean covers later theorems as well.
        source = AUDIT / name if name == 'Audit.lean' else ROOT / 'lean' / name
        assert sha(source) == expected, f'Changed since replay: {name}'
        replayed[name] = expected
        sources[name] = source
assert len(replayed) == 16  # 15 modules and Audit.lean
checks = (AUDIT / 'validation.txt').read_text()
assert checks.count('direct minimization agrees') == 30
assert checks.count('two-crossing construction, 6 second-order transitions') == 2
assert '22995' in checks and 'derivative identity' in checks
assert (AUDIT/'symbolic-checks.txt').read_text().startswith('PASS:')
for source, name in [(ROOT/'lean/Fractals/Shadows.lean', 'Shadows.lean'),
                     (AUDIT/'lean-replay.log', 'lean-replay.log'),
                     (AUDIT/'validation.txt', 'validation.txt'),
                     (AUDIT/'symbolic-checks.txt', 'symbolic-checks.txt')]:
    shutil.copyfile(source, DEST/name)
if (AUDIT/'proof-note.pdf').exists():
    shutil.copyfile(AUDIT/'proof-note.pdf', DEST/'proof-note.pdf')
with zipfile.ZipFile(DEST/'lean-sources.zip', 'w', compression=zipfile.ZIP_DEFLATED) as archive:
    for name, source in sorted(sources.items()):
        archive.write(source, 'lean/' + name)
    for source in sorted((ROOT/'lean').glob('*.sh')):
        archive.write(source, source.relative_to(ROOT))
manifest = {
    'date': '2026-11-15',
    'proof_scope': {
        'projection': 'G-delta necessary condition: Lean checked, standard axioms only',
        'category_counterexample': 'written proof; not formalized',
        'carpets': 'written proof based on published Corollary D; not formalized or externally reviewed',
        'computations': 'exact integer allocation counts and rational cancellation checks; high-precision construction checks are not interval certificates',
    },
    'toolchain': {'lean': '4.35.0', 'lean_commit': 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc',
        'installed_mathlib_git_revision': '56a005855ea17e0b0958f73ec801ae140b0a1679',
        'scope': 'Project modules rebuilt; installed Mathlib dependencies reused'},
    'replayed_sources': replayed,
    'artifacts': {name: sha(DEST/name) for name in ['Shadows.lean','lean-replay.log','validation.txt','symbolic-checks.txt','lean-sources.zip','proof-note.pdf'] if (DEST/name).exists()},
    'sources': [
        {'url':'https://arxiv.org/abs/2401.07168v4','scope':'Section 2.1, Corollary D, Remark 2.3, published five-map/six-transition example in Section 2.4.2, Question 2.5'},
        {'url':'https://research-repository.st-andrews.ac.uk/bitstream/10023/10511/1/assouad_random_ETDS_v2.pdf','scope':'Section 6.4: precedent for G-delta superlevels'},
        {'url':'https://jonathan-fraser.github.io/homepage/Chapter17.pdf','scope':'Bonus question 1, version 8 January 2025'},
    ],
    'novelty': 'No prior stated uniform carpet bound or two-map entropy application found in targeted searches; priority not established. The projection G-delta method has explicit prior art.',
}
(AUDIT/'provenance.json').write_text(json.dumps(manifest,indent=2)+'\n')
shutil.copyfile(AUDIT/'provenance.json',DEST/'provenance.json')
print('Packaged exact replay sources, 32 construction cross-checks and provenance')
