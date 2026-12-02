"""Package the structural proof note locally, recording precisely what was checked."""
from pathlib import Path
import hashlib
import json
import runpy
import shutil
import zipfile

ROOT=Path(__file__).resolve().parents[1]
AUDIT=ROOT/'research/2026-11-15-structural'
DEST=ROOT/'memory-lab/open/research/structural'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
checks=(AUDIT/'verification.txt').read_text()
assert checks.count('independent minimization agrees')==8
assert '858 finite rational block cases' in checks and 'Traceback' not in checks
cert=json.loads((AUDIT/'six-map-certificate.json').read_text())
assert runpy.run_path(str(ROOT/'scripts/research/carpets/certify_six.py'))['verify']()==cert
assert cert['sample_signs']==[1,-1,1,-1]
assert len(cert['crossing_upper_certificate']['K_prime_terms'])==4
for name in ['six-map-certificate.json','six-map-verification.txt','verification.txt','sharp-family-examples.json']:
    shutil.copyfile(AUDIT/name,DEST/name)
for name in ['certify_six.py','structural_checks.py']:
    shutil.copyfile(ROOT/'scripts/research/carpets'/name,DEST/name)
if (AUDIT/'structural-note.pdf').exists():
    shutil.copyfile(AUDIT/'structural-note.pdf',DEST/'structural-note.pdf')
with zipfile.ZipFile(DEST/'reproduction-sources.zip','w',compression=zipfile.ZIP_DEFLATED) as z:
    for path in sorted((ROOT/'scripts/research/carpets').glob('*.py')):
        z.write(path,path.relative_to(ROOT))
    for path in [DEST/'index.html',DEST/'engine.mjs',DEST/'app.mjs',DEST/'page.css',AUDIT/'six-map-certificate.json']:
        z.write(path,path.relative_to(ROOT))
    for path in [DEST.parent/'contributions/index.html',DEST.parent/'contributions/proof-note.pdf',ROOT/'lean/Fractals/Shadows.lean']:
        z.write(path,path.relative_to(ROOT))
manifest=dict(date='2026-11-15',
    scope=dict(binary_realization='Complete local written proof; not formalized or externally reviewed',
        projection_necessity='Previously Lean-checked in Fractals/Shadows.lean; unchanged this turn',
        sharp_two_map_family='Complete local written proof using prior entropy lemma, classical DS2 bound and published carpet formula',
        six_map_example='Exact rational interval signs and derivative enclosures; exact coefficient test plus Rolle bounds crossings; published formula gives exactly eight transitions',
        finite_checks='858 rational block cases and eight high-precision carpet examples; these do not replace the infinite written proofs'),
    superseded_by=dict(page='/open/research/deeper/',
        scope='The later note proves the full profile classification in Lean, proves the two-map crossing lemma in Lean, and improves the six-map lower bound from 8 to 10. This earlier example still has exactly 8 transitions.'),
    unresolved=['Exact f(N) for N >= 6','Sharp general growth of f(N)','General fixed-ambient-dimension profiles beyond the later special cases','External review and publication priority'],
    reproduction=['python scripts/research/carpets/certify_six.py','uv run --with mpmath --with numpy python scripts/research/carpets/structural_checks.py'],
    sources=[dict(url='https://arxiv.org/abs/1811.00951v3',scope='Theorem 2.1 and thin-block/parabola placement method'),
        dict(url='https://arxiv.org/abs/2401.07168v4',scope='Pressure formula and Corollary D; published five-map/six-transition example'),
        dict(url='https://web.eecs.umich.edu/~pettie/papers/DS-JACM.pdf',scope='Classical order-two Davenport–Schinzel bound',sha256=sha(DEST/'pettie-ds.pdf'))],
    literature_search=dict(date='2026-11-15',queries=['Assouad G-delta projection realization','Assouad projections irrational directions','Assouad projection Baire profiles','Gatzouras Davenport transitions'],
        finding='No matching binary realization or sharp two-map-column theorem found in targeted searches; absence is not proof of priority'),
    artifacts={p.name:sha(p) for p in sorted(DEST.iterdir()) if p.is_file() and p.name!='provenance.json'})
if (AUDIT/'remote-certificate.txt').exists():
    manifest['remote_certificate_log_sha256']=sha(AUDIT/'remote-certificate.txt')
manifest['test_logs']={p.name:sha(p) for p in sorted(AUDIT.glob('*tests.txt'))}
(AUDIT/'provenance.json').write_text(json.dumps(manifest,indent=2)+'\n')
shutil.copyfile(AUDIT/'provenance.json',DEST/'provenance.json')
print('Packaged structural proofs, exact certificate, cross-checks, reproduction sources and hashes')
