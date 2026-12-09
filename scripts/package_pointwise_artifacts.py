"""Put the Lean files and the build records of the pointwise Assouad spectrum next to its page
(memory-lab/open/research/pointwise-spectrum/lean/), after a check that each file is the one that the build
records name by its SHA-256 hash. The list of statements is the section of lean/README.md.

The second page on this subject (memory-lab/open/research/pointwise-further/) links to the same folder for the Lean
files. Its own downloads, the research note and the scripts of the computations, are copied to its folder files/.

Run:  python scripts/package_pointwise_artifacts.py
"""
from pathlib import Path
import hashlib
import re
import shutil

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
RECORDS = ROOT / 'research/2026-12-09-pointwise'
DEST = ROOT / 'memory-lab/open/research/pointwise-spectrum/lean'
FURTHER = ROOT / 'memory-lab/open/research/pointwise-further/files'
LOGS = ['lake-build.log', 'lake-build-2.log', 'lake-build-3.log']


def main():
    # the hashes of the records; a later record wins
    built = {}
    for name in LOGS:
        text = (RECORDS / name).read_text()
        assert 'exit code 0' in text and 'sorryAx' not in text, f'{name} does not record a build that passed'
        built.update({path: digest for digest, path in re.findall(r'^([0-9a-f]{64})  (\S+)$', text, re.M)})
    DEST.mkdir(exist_ok=True)
    for old in DEST.iterdir():
        old.unlink()
    files = sorted((LEAN / 'Fractals/Pointwise').glob('*.lean'))
    assert len(files) == 27, f'{len(files)} Lean files'
    for file in files:
        key = f'Fractals/Pointwise/{file.name}'
        assert built.get(key) == hashlib.sha256(file.read_bytes()).hexdigest(), f'{key} is not the file of the build records'
        assert 'sorry' not in file.read_text(), f'{key} has a gap'
        shutil.copy(file, DEST / file.name)
    for name in LOGS:
        shutil.copy(RECORDS / name, DEST / name)
    # the statements: the section of lean/README.md, with the paths of this folder
    readme = (LEAN / 'README.md').read_text()
    section = re.search(r'^## The pointwise Assouad spectrum\n.*?(?=^## )', readme, re.M | re.S)
    assert section, 'lean/README.md has no section on the pointwise Assouad spectrum'
    text = section[0].replace('The folder `Fractals/Pointwise/` holds', 'This folder holds')
    text = text.replace('`../research/2026-12-09-pointwise/five-directions.md`',
                        '`five-directions.md` (a download of the page `/open/research/pointwise-further/`, not in this folder)')
    text = text.replace('../research/2026-12-09-pointwise/', '').replace('Fractals/Pointwise/', '')
    text = text.replace('a working note in `theory/`, which', 'a working note of this project, which')
    assert '../' not in text, 'the section points outside this folder'
    (DEST / 'README.md').write_text('# The pointwise Assouad spectrum: the Lean files\n\n'
        'This folder holds the 27 files of `lean/Fractals/Pointwise/` of the project and the three records of their build.\n'
        'The text below is the section of `lean/README.md` on these files. To compile them, use the whole Lake project\n'
        'in the folder `lean/` of the repository; these files import each other and Mathlib.\n\n' + text[text.index('\n') + 1:].lstrip('\n'))
    print(f'Packaged {len(files)} Lean files, {len(LOGS)} build records and README.md')
    # the second page: the note and the scripts
    FURTHER.mkdir(exist_ok=True)
    for old in FURTHER.iterdir():
        old.unlink()
    extra = [RECORDS / 'five-directions.md', *sorted((ROOT / 'scripts/research/pointwise').glob('*.py'))]
    for file in extra:
        assert '/home/' not in file.read_text(), f'{file.name} names a private folder'
        shutil.copy(file, FURTHER / file.name)
    print(f'Copied the note and {len(extra) - 1} scripts for the second page')


if __name__ == '__main__':
    main()
