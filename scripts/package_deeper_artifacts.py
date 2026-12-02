"""Package the note "Every profile, ten transitions": rebuild the page, rerun the exact certificate,
copy the proofs, scripts, results and Lean files next to the page, and record hashes.

Run:  python scripts/package_deeper_artifacts.py
"""
from pathlib import Path
import hashlib
import json
import re
import runpy
import shutil
import zipfile

ROOT = Path(__file__).resolve().parents[1]
AUDIT = ROOT/'research/2026-11-15-deeper'
DEST = ROOT/'memory-lab/open/research/deeper'
LEAN = ROOT/'lean/Fractals'
REVIEW = ROOT/'research/2026-11-15-review'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

# 1. the exact certificate must reproduce
cert = json.loads((AUDIT/'ten-transition-certificate.json').read_text())
assert runpy.run_path(str(ROOT/'scripts/research/carpets/certify_ten.py'))['verify']() == cert
assert [c['transitions'] for c in cert['carpets']] == [10, 12]
cert16 = json.loads((AUDIT/'sixteen-transition-certificate.json').read_text())
assert runpy.run_path(str(ROOT/'scripts/research/carpets/certify_sixteen.py'))['verify']() == cert16
assert [c['transitions_at_least'] for c in cert16['carpets']] == [16, 18]
chain = json.loads((AUDIT/'chain-model.json').read_text())
assert runpy.run_path(str(ROOT/'scripts/research/carpets/chain_model.py'))['verify']() == chain
assert [row['parts'] for row in chain] == [3*k + 2 for k in range(1, 9)]

# 2. require a fresh replay whose source hashes match the files being packaged.
log = (AUDIT/'lean-build.log').read_text()
lean_files = ['TenTransitions.lean', 'ExpSums.lean', 'TwoMap.lean']
profile_dir = LEAN/'Profile'
profile_files = sorted(profile_dir.glob('*.lean')) if profile_dir.exists() else []
profile_done = bool(profile_files) and 'exists_compact_countable_profile' in log
assert 'FRESH REVIEW REPLAY COMPLETE' in log, 'A fresh project replay is required'
logged_hashes = dict((name, digest) for digest, name in
                     re.findall(r'^([0-9a-f]{64})  src/Fractals/(.+\.lean)$', log, re.M))
dependency_files = [LEAN/name for name in ['Takagi.lean', 'Assouad.lean', 'Shadows.lean'] + lean_files] + profile_files
for path in dependency_files:
    name = str(path.relative_to(LEAN))
    assert logged_hashes.get(name) == sha(path), f'Lean source differs from replay: {name}'
for name in ['exists_four_changes', 'expSum_zeros_ncard_le', 'psiTwo_psiThree_crossings_pos',
             'twoMap_crossings_le_two', 'assouadDimLE_of_coordinate_images',
             'no_positive_dimension_with_two_zero_shadows'] + (['exists_compact_countable_profile', 'isProfile_iff_isGδ'] if profile_done else []):
    line = next(x for x in log.splitlines() if f".{name}'" in x)
    assert line.endswith('depends on axioms: [propext, Classical.choice, Quot.sound]'), line
assert 'FAILED' not in log and 'sorryAx' not in log and 'error' not in log
for path in [LEAN/name for name in lean_files] + profile_files:
    assert 'sorry' not in path.read_text() and 'native_decide' not in path.read_text()

# 3. the scan must end with the stated maxima
scan = (AUDIT/'entropy-ratio-scan.txt').read_text()
assert scan.count('largest number of critical points: 2') == 2
assert 'largest number of sign changes of F: 4' in scan

# 4. build the page and copy the files
runpy.run_path(str(ROOT/'scripts/build_deeper_note.py'))['build']()
for name in ['proofs.md', 'ten-transition-certificate.json', 'sixteen-transition-certificate.json', 'chain-model.json',
             'entropy-ratio-scan.txt', 'lean-build.log']:
    shutil.copyfile(AUDIT/name, DEST/name)
shutil.copyfile(REVIEW/'review.json', DEST/'review.json')
for name in ['certify_ten.py', 'certify_sixteen.py', 'certify_six.py', 'chain_model.py', 'entropy_ratio_scan.py']:
    shutil.copyfile(ROOT/'scripts/research/carpets'/name, DEST/name)
for name in lean_files:
    shutil.copyfile(LEAN/name, DEST/name)
(DEST/'Profile').mkdir(exist_ok=True)
for path in profile_files:
    shutil.copyfile(path, DEST/'Profile'/path.name)
if (AUDIT/'deeper-note.pdf').exists():
    shutil.copyfile(AUDIT/'deeper-note.pdf', DEST/'deeper-note.pdf')
with zipfile.ZipFile(DEST/'reproduction-sources.zip', 'w', compression=zipfile.ZIP_DEFLATED) as z:
    for path in sorted((ROOT/'scripts/research/carpets').glob('*.py')):
        z.write(path, path.relative_to(ROOT))
    for path in [ROOT/'scripts/build_deeper_note.py', ROOT/'scripts/package_deeper_artifacts.py',
                 AUDIT/'proofs.md', AUDIT/'ten-transition-certificate.json', AUDIT/'sixteen-transition-certificate.json',
                 AUDIT/'chain-model.json', AUDIT/'entropy-ratio-scan.txt', LEAN/'Takagi.lean', LEAN/'Assouad.lean',
                 AUDIT/'lean-build.log', ROOT/'lean/check.sh', LEAN/'Shadows.lean',
                 DEST/'engine.mjs', DEST/'app.mjs', DEST/'template.html', DEST/'page.css',
                 ROOT/'tests/deeper.test.mjs', REVIEW/'replay.sh', REVIEW/'review.json',
                 REVIEW/'solver_regression.py', REVIEW/'solver-regression.json', REVIEW/'certificates.json',
                 REVIEW/'solver-validation.log', REVIEW/'unit-tests.txt'] + [LEAN/n for n in lean_files] + profile_files:
        z.write(path, path.relative_to(ROOT))

manifest = dict(
    date='2026-11-15',
    scope=dict(
        profile_classification=('Written proof of 3 => 2 (research/2026-11-15-deeper/proofs.md, Part I); '
                                + ('Lean: Fractals/Profile, exists_compact_countable_profile; the two directions are joined in isProfile_iff_isGδ' if profile_done
                                   else 'not formalized') + '; 1 => 3 is Lean-checked in Fractals/Shadows.lean'),
        two_map_bound='Lean: Fractals/TwoMap.lean, twoMap_crossings_le_two',
        coordinate_dimension_obstruction=('Lean: Fractals/Profile/Positive.lean; coordinate image covers multiply, '
                                          'and two zero-dimensional orthogonal shadows rule out positive ambient dimension. '
                                          'The general-direction change of coordinates is written.'),
        fixed_dimension_realizations=('Written proofs in Part IV: Theorem 6 (a profile containing a zero), '
                                      'Theorem 7 (at most one exceptional direction), Theorem 8 '
                                      '(at most two exceptions, ambient dimension at least one). Not formalized; '
                                      'consequences of the classification and standard Cantor/product arguments.'),
        descartes_rule='Lean: Fractals/ExpSums.lean, expSum_zeros_ncard_le (distinct zeros)',
        six_map_carpet=('Sign pattern and exact count of crossings in Lean (TenTransitions.lean, ExpSums.lean); '
                        't_min, t_max, separation and the count by exact rational arithmetic (certify_ten.py); '
                        'the spectrum formula and Corollary D are taken from arXiv:2401.07168 and are not formalized'),
        seven_map_carpet='Exact rational arithmetic (certify_ten.py) and the solver gl.py; not in Lean',
        eight_and_nine_map_carpets='Exact rational arithmetic (certify_sixteen.py): at least 16 and 18 points; the solver '
                                   'gl.py finds exactly 16 and 18; not in Lean',
        general_lower_bound=('Written proof (Theorem 4: Lemma M, Lemma K); the model of Lemma K is computed exactly for '
                             'k = 1..8 (chain_model.py); no explicit carpet for N >= 10; not in Lean'),
        four_is_maximal='Numerical evidence only (entropy_ratio_scan.py); a conjecture'),
    unresolved=['f(6) is 10, 12 or 14', 'The growth of f(N): 3N - 9 <= f(N) <= N^2 - 5N + 8', 'Profiles of sets of positive '
                'dimension beyond the special cases of Theorems 6–8, and in higher dimensions',
                'Review outside this project and publication priority'],
    lean_source_hashes=logged_hashes,
    reproduction=['python scripts/research/carpets/certify_ten.py', 'python scripts/research/carpets/certify_sixteen.py',
                  'python scripts/research/carpets/chain_model.py',
                  'uv run --with numpy --with mpmath python scripts/research/carpets/entropy_ratio_scan.py',
                  'cd lean && ./check.sh <tag> Fractals/Takagi.lean Fractals/Assouad.lean Fractals/Shadows.lean '
                  'Fractals/Profile/Gauge.lean Fractals/Profile/Cantor.lean Fractals/Profile/Blocks.lean '
                  'Fractals/Profile/OpenSys.lean Fractals/Profile/Main.lean Fractals/Profile/Classification.lean '
                  'Fractals/Profile/Positive.lean '
                  'Fractals/TenTransitions.lean '
                  'Fractals/ExpSums.lean Fractals/TwoMap.lean',
                  'bash research/2026-11-15-review/replay.sh',
                  'uv run --with mpmath python research/2026-11-15-review/solver_regression.py',
                  'python scripts/package_deeper_artifacts.py'],
    sources=[dict(url='https://arxiv.org/abs/1811.00951', scope='Fraser-Kaenmaki: upper semicontinuous profiles; finite '
                                                              'Cantor sets and the outline of the construction'),
             dict(url='https://jonathan-fraser.github.io/homepage/Chapter17.pdf', scope='Bonus question 1 (version of 8 January 2025)'),
             dict(url='https://arxiv.org/abs/2401.07168', scope='Spectrum formula, Corollary D, the question about f(N) '
                                                              '(Question 2.5; 2.9 in the fourth arXiv version)'),
             dict(url='https://arxiv.org/abs/2503.21923v2', scope='Wu, Theorem 1.15: at most countably many exceptional directions'),
             dict(url='https://arxiv.org/abs/math/0212178', scope='Li–Rojas–Wang, Theorem 1(a): at most 14 isolated positive roots for a (3,4) fewnomial system; real exponents allowed'),
             dict(url='https://arxiv.org/abs/1205.1015', scope='Koiran–Portier–Tavenas, Corollary 16: the bound 62 is weaker in this case')],
    literature_search=dict(date='2026-11-15', finding='No paper with the classification of profiles or with bounds for f(N) '
                           'was found (arXiv searches, the papers that cite the sources as far as they could be '
                           'reached, Fraser\'s list). Absence is not proof of priority.'),
    artifacts={str(p.relative_to(DEST)): sha(p) for p in sorted(DEST.rglob('*'))
               if p.is_file() and p.name != 'provenance.json'})
(AUDIT/'provenance.json').write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + '\n')
shutil.copyfile(AUDIT/'provenance.json', DEST/'provenance.json')
print('Packaged: page, proofs, certificate, scan, Lean files, sources and hashes'
      + (' (with the Lean proof of the classification)' if profile_done else ''))
