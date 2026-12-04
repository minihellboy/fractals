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
import subprocess
import sys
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
six_map_upper = runpy.run_path(str(ROOT/'scripts/research/carpets/six_map_upper.py'))['verify']()
assert six_map_upper == dict(initial_triangles=30, variance_leaves=120, pressure_leaves=2,
                             pressure_histories=11, maximum_depth=10, normalized_area='1')
entropy_lower = runpy.run_path(str(ROOT/'scripts/research/shadows/entropy_witness.py'))['verify']()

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
# the search in the model of Lemma M (Proposition E): Lemma K gives 3k + 2 parts, and no set gives more
envelope = (AUDIT/'envelope-search.txt').read_text().splitlines()
rows = [[int(x) for x in line.split()[:6]] for line in envelope[1:7]]
assert [r[:3] for r in rows] == [[k, 3*k + 2, 3*k + 2] for k in range(1, 7)] and all(max(r[3:6]) <= r[1] for r in rows)
assert envelope[-1] == 'No envelope with more than 3k + 2 parts was found.'
# the digit sets of Part V: for algebraic t both ratios decrease and the largest b increases with M
shadows = (AUDIT/'arithmetic-shadows.txt').read_text().splitlines()
for label in ['sqrt 2', 'golden ratio', '1/sqrt 2', 'cube root of 2']:
    found = [line.split() for line in shadows if line.startswith(label + ' M=')]
    values = [(float(w[-5]), float(w[-4]), float(w[-1])) for w in found]
    assert len(values) == 3 and all(x[0] > y[0] and x[1] > y[1] and x[2] < y[2] for x, y in zip(values, values[1:])), label
assert any(line.startswith('largest value 1.6309; log 6 / log 3 = 1.6309') for line in shadows)

# Replay the two new exact finite checks before recording their source hashes.
for path in [ROOT/'scripts/research/shadows/amplified_digits.py',
             ROOT/'scripts/research/carpets/variance_region.py']:
    subprocess.run([sys.executable, str(path)], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)

# 4. build the page and copy the files
runpy.run_path(str(ROOT/'scripts/build_deeper_note.py'))['build']()
for name in ['proofs.md', 'ten-transition-certificate.json', 'sixteen-transition-certificate.json', 'chain-model.json',
             'entropy-ratio-scan.txt', 'envelope-search.txt', 'arithmetic-shadows.txt', 'lean-build.log']:
    shutil.copyfile(AUDIT/name, DEST/name)
shutil.copyfile(REVIEW/'review.json', DEST/'review.json')
for name in ['certify_ten.py', 'certify_sixteen.py', 'certify_six.py', 'chain_model.py', 'entropy_ratio_scan.py', 'envelope_search.py', 'variance_region.py', 'six_map_upper.py']:
    shutil.copyfile(ROOT/'scripts/research/carpets'/name, DEST/name)
shadow_scripts = sorted((ROOT/'scripts/research/shadows').glob('*.py'))
for path in shadow_scripts:
    shutil.copyfile(path, DEST/path.name)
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
                 AUDIT/'chain-model.json', AUDIT/'entropy-ratio-scan.txt', AUDIT/'envelope-search.txt', AUDIT/'arithmetic-shadows.txt',
                 LEAN/'Takagi.lean', LEAN/'Assouad.lean',
                 AUDIT/'lean-build.log', ROOT/'lean/check.sh', LEAN/'Shadows.lean',
                 DEST/'engine.mjs', DEST/'app.mjs', DEST/'template.html', DEST/'page.css',
                 ROOT/'tests/deeper.test.mjs', REVIEW/'replay.sh', REVIEW/'review.json',
                 REVIEW/'solver_regression.py', REVIEW/'solver-regression.json', REVIEW/'certificates.json',
                 REVIEW/'solver-validation.log', REVIEW/'unit-tests.txt'] + [LEAN/n for n in lean_files] + profile_files + shadow_scripts:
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
        four_is_maximal='Numerical evidence only (entropy_ratio_scan.py); a conjecture',
        three_shadows=('Added 2026-12-03. Written proof (Part IV.5, Theorem 9): a tight pair of shadows with dimensions '
                       'strictly between 0 and 1 forces every third shadow to be larger. Tool: Theorem 2.8 of Hochman, '
                       'arXiv:1212.1873 (Annals of Mathematics 180 (2014)), read in the source of the paper. Not formalized. '
                       'Internal referee (a second project agent, 2026-12-03): every step recomputed, no error reported in '
                       'Theorem 9, Lemma N, Lemma P or Theorem 10; one false remark in IV.7 was corrected. Not checked: '
                       'the proof of Hochman\'s theorem; novelty.'),
        three_special_directions=('Added 2026-12-03. Written proofs (Part IV.6: Lemma N, Lemma P, Theorem 10): the exact '
                                  'criterion for profiles that differ from 1 in at most three directions. Not formalized.'),
        model_maximum=('Added 2026-12-03. Written proof (Part II.3, Proposition E): the model of Lemma M has at most '
                       '3k + 2 parts. Numerical test for k = 1..6 (envelope_search.py). Not in Lean.'),
        local_profile=('Added 2026-12-03 (Part V). Written proofs: Proposition 11 (first properties of the local profile), '
                       'Lemma Q, Theorem 12 (dictionary between inequalities for the local profile and for the projections of '
                       'finite subsets of Z^2), Corollary 13 (from Theorem 1.1 of Katz and Tao, arXiv:math/9906097), Lemma R, '
                       'Theorem 14 (any finite number of special directions with algebraic cross-ratios), Proposition 15 '
                       '(a transcendental cross-ratio, under a condition on the uniform exponent), Theorem 16 (local form of '
                       'Theorem 9). Internal referee (a third project agent, 2026-12-03): every step checked, brute-force '
                       'checks of Lemma Q, of the constants of Theorem 12, of the facts of Lemma R for Q(2^(1/3)) and of the '
                       'information inequality of Theorem 16; no mathematical error reported; ten points of wording were '
                       'corrected. Numerical test: arithmetic_shadows.py. Not formalized. Not checked: the cited theorems '
                       '(Katz-Tao, Hochman, Davenport-Schmidt, Bugeaud, Poels) beyond their statements; novelty.')),
    part_vi=dict(scope='Theorems 17 and 18 answer B2 and B7. Corollary 18a gives the local gap. Propositions 19 and 20 prove regional bounds for C1. Proposition 21 and Corollary 21a transfer sharpness in B6 to fixed ambient dimensions below half the unrestricted optimal constant.',
                 verification='Project proofs. Exact finite gap example, rational interval certificate and analytical sector proof. Independent review and Lean formalization remain outstanding.'),
    part_vii=dict(scope='Theorems 22–24 determine the fixed-dimension sums–differences constant, construct purely local cores for finite exceptional directions with algebraic cross-ratios at dimension at least one, and prove f(6)=10. Corollary 24a improves larger-budget upper bounds. Corollary 22a gives the fixed-dimension arithmetic Kakeya equivalence. Proposition 25 and Corollary 25a give nonattainment and a 15-point lower witness. Proposition 26 and Corollary 26a give product and weak-tangent obstructions.',
                  six_map_upper=six_map_upper, entropy_lower=entropy_lower, verification='Exact polynomial certificate replayed in the package with standard-library integer arithmetic. The same algorithm has also been replayed with FLINT. Corollary 25a uses correctly rounded logarithms with rational interval endpoints. Part VII awaits external review and Lean formalization.'),
    unresolved=['The exact seven-map maximum (12 <= f(7) <= 20) and growth at larger budgets', 'Profiles of sets of positive '
                'dimension beyond the special cases of Theorems 6–8, 10 and 17 (two small shadows with the usual value '
                'below one; general infinite profiles subject to Theorem 18), '
                'and in higher dimensions',
                'Existence of purely local cores at a prescribed dimension in general',
                'The numerical value of the best constant in Corollary 13 (the sums-differences problem of Katz and Tao)',
                'Review outside this project and publication priority'],
    lean_source_hashes=logged_hashes,
    reproduction=['python scripts/research/carpets/certify_ten.py', 'python scripts/research/carpets/certify_sixteen.py',
                  'python scripts/research/carpets/chain_model.py',
                  'uv run --with numpy --with mpmath python scripts/research/carpets/entropy_ratio_scan.py',
                  'python scripts/research/carpets/envelope_search.py',
                  'python scripts/research/shadows/arithmetic_shadows.py',
                  'python scripts/research/shadows/amplified_digits.py',
                  'python scripts/research/shadows/entropy_witness.py',
                  'python scripts/research/shadows/projection_windows.py',
                  'python scripts/research/carpets/variance_region.py --radius 1/250',
                  'python scripts/research/carpets/six_map_upper.py',
                  'uv run --no-project --with python-flint python scripts/research/carpets/six_map_upper.py --backend flint',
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
             dict(url='https://arxiv.org/abs/1205.1015', scope='Koiran–Portier–Tavenas, Corollary 16: the bound 62 is weaker in this case'),
             dict(url='https://arxiv.org/abs/1212.1873', scope='Hochman, Theorem 2.8 (inverse theorem for entropy on the line): the tool of Theorem 9'),
             dict(url='https://arxiv.org/abs/1802.03324', scope='Fraser–Howroyd–Yu, Corollary 2.4: dim_A(F + F) > dim_A F for 0 < dim_A F < 1; the case of a product A × A of Theorem 9'),
             dict(url='https://arxiv.org/abs/math/9906097', scope='Katz–Tao, Theorem 1.1: the bounds 11/6 and 7/4 for sums and differences; used in Corollary 13'),
             dict(url='https://arxiv.org/abs/1712.02108', scope='Green–Ruzsa, Conjecture 3: the arithmetic Kakeya conjecture in the form used in V.3'),
             dict(url='https://arxiv.org/abs/1404.3745', scope='Lemm, Theorem 2.1: the lower bound 1.77898 for three slopes'),
             dict(url='https://arxiv.org/abs/2511.15135', scope='Tao, Theorem 1.3: the best constant for a fourth rational slope (entropy form)'),
             dict(url='https://arxiv.org/abs/math/0406064', scope='Bugeaud–Laurent: definition of the uniform exponent; Theorems 2.3 and 2.5 quote the facts used in V.5'),
             dict(url='https://arxiv.org/abs/2405.07219', scope='Poëls: the bound 2d − 2 for d ≥ 4, and the open question for d ≥ 3'),
             dict(url='https://arxiv.org/abs/2605.20412', scope='Fraser, Theorem 2.5: its proof has the local covering inequality; nearest earlier work to Proposition 11'),
             dict(url='https://arxiv.org/abs/2212.10128', scope='Conlon–Lim, Theorem 1.1: sums of transcendental dilates; the digit sets of Konyagin and Łaba'),
             dict(url='https://arxiv.org/abs/1609.07802', scope='Shmerkin, Theorem 1.11 on dynamically driven convolutions, used in Theorem 23'),
             dict(url='https://arxiv.org/abs/1404.1016', scope='Fraser–Henderson–Olson–Robinson on failure of weak separation, used in Proposition 26'),
             dict(url='https://arxiv.org/abs/2610.26119', scope='Anttila–Fraser, Theorem 2.1 on multiplicatively independent ratios, used in Proposition 26'),
             dict(url='https://arxiv.org/abs/2611.19594', scope='Farnamfar, arithmetic upper bound for the numerical constant in B6')],
    literature_search=dict(date='2026-11-15', finding='No paper with the classification of profiles or with bounds for f(N) '
                           'was found (arXiv searches, the papers that cite the sources as far as they could be '
                           'reached, Fraser\'s list). Absence is not proof of priority.'),
    literature_search_2026_12_03=dict(
        date='2026-12-03',
        finding=('No statement of Theorem 9 or Theorem 10, and no condition on three or more directions for the Assouad '
                 'dimension, was found. Nearest: Fraser–Howroyd–Yu, arXiv:1802.03324, Corollary 2.4 (F + F) and Theorem 2.1 '
                 '(two sets, upper box dimension); the three-direction step of Bourgain\'s discretized projection theorem '
                 'as described in Orponen, arXiv:1504.07189 (one scale, regular sets, exponent 1/2). The pair bound of '
                 'Proposition 5 is known (Falconer, arXiv:2602.22002).'),
        searched=('arXiv metadata searches; every title of the 278 arXiv records that mention "Assouad"; zbMATH Open and '
                  'OpenAlex keyword searches; the papers that cite Fraser–Käenmäki, Fraser–Howroyd–Yu, Orponen 2021 and '
                  'Fraser–Orponen, by title'),
        not_checked=('Bourgain 2010 and Dyatlov–Zahl in the original; MathSciNet and Google Scholar; full text across '
                     'arXiv; journal versions. Absence is not proof of priority.')),
    literature_search_local_profile=dict(
        date='2026-12-03',
        finding=('No definition of the local profile, no statement of Theorem 12, and no paper that connects the Assouad '
                 'dimension with sums-differences, the arithmetic Kakeya conjecture or sums of dilates was found. Nothing '
                 'was found on four projections or on dim_A(A + tA) that uses algebraic or Diophantine properties of t. '
                 'Nearest: the proofs of Fraser–Orponen (arXiv:1509.01128) and of Fraser, arXiv:2605.20412, Theorem 2.5, '
                 'which bound the shadow of the part of the set in a ball; Cowen-Breen and co-authors, arXiv:2011.07056 '
                 '(arithmetic Kakeya with box and packing dimensions of sets that contain progressions).'),
        not_checked=('Davenport–Schmidt 1969, Bugeaud 2000 and Roy 2004 in the original (their statements are taken '
                     'from Bugeaud–Laurent and Poëls); the proofs of the preprints arXiv:2611.19594 and arXiv:2511.15135; '
                     'whether the proofs of Orponen 2021 and Wu give bounds for the local profile. Absence is not proof '
                     'of priority.')),
    artifacts={str(p.relative_to(DEST)): sha(p) for p in sorted(DEST.rglob('*'))
               if p.is_file() and p.name != 'provenance.json'})
(AUDIT/'provenance.json').write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + '\n')
shutil.copyfile(AUDIT/'provenance.json', DEST/'provenance.json')
print('Packaged: page, proofs, certificate, scan, Lean files, sources and hashes'
      + (' (with the Lean proof of the classification)' if profile_done else ''))
