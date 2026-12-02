"""Fetch public primary sources; record hashes and extract searchable text."""
from concurrent.futures import ThreadPoolExecutor
from datetime import date
from pathlib import Path
import hashlib, json, os, re, subprocess, urllib.request

ROOT = Path(__file__).resolve().parent
PAPERS = ROOT.parents[1] / 'memory-lab/open/research/papers'
IDS = '''2608.11145 2610.37477 2609.39524 2305.08181 1611.04172
2107.07185 2009.03628 2610.10511 2611.09066 2610.15485 2509.22042
2610.23295 2503.21923 2606.28830 2610.26119 2607.14740 2401.07168
2609.35092 2509.02882 2502.17655 2601.14411 2308.08819
2611.00425 2409.03235 2512.24171 2309.05050 2502.01140 2610.37625
2610.40520 2310.17299 2606.10496 2610.35502 2609.37388 2610.40601
2512.17753 1811.00951'''.split()
SOURCES = [(x, f'https://arxiv.org/pdf/{x}') for x in IDS]
SOURCES += [('fraser-open-problems', 'https://jonathan-fraser.github.io/homepage/Chapter17.pdf')]
SOURCES += [('fraser-miao-troscheit', 'https://research-repository.st-andrews.ac.uk/bitstream/10023/10511/1/assouad_random_ETDS_v2.pdf')]
MANIFEST = ROOT / 'manifest.json'
PREVIOUS = {row['id']: row for row in json.loads(MANIFEST.read_text())} if MANIFEST.exists() else {}

def fetch(item):
    key, url = item
    out = PAPERS / (key + '.pdf')
    row = {**PREVIOUS.get(key, {}), 'id': key, 'url': url, 'pdf': os.path.relpath(out, ROOT)}
    try:
        if not out.exists():
            # Reproduce the archived version when a PDF needs to be restored.
            req = urllib.request.Request(row.get('version_url', url), headers={'User-Agent': 'Fractals-literature-review/1.0'})
            with urllib.request.urlopen(req, timeout=55) as response:
                data = response.read()
                row['resolved_url'] = response.url
            if not data.startswith(b'%PDF'):
                raise ValueError('Response was not a PDF')
            out.write_bytes(data)
            row['accessed'] = date.today().isoformat()
        data = out.read_bytes()
        row.update(bytes=len(data), sha256=hashlib.sha256(data).hexdigest())
        text = ROOT / 'text' / (key + '.txt')
        subprocess.run(['pdftotext', '-layout', str(out), str(text)], check=True, capture_output=True)
        row.update(text=str(text.relative_to(ROOT)), status='downloaded')
        contents = text.read_text()
        row['first_page_header'] = '\n'.join(contents.splitlines()[:18])
        version = re.search(r'arXiv:\s*' + re.escape(key) + r'(v\d+)', contents)
        if version:
            row.update(version=version[1], version_url=f'https://arxiv.org/pdf/{key}{version[1]}')
        row.pop('error', None)
    except Exception as exc:
        row.update(status='failed', error=str(exc))
    print(key, row['status'], flush=True)
    return row

if __name__ == '__main__':
    PAPERS.mkdir(parents=True, exist_ok=True)
    (ROOT / 'text').mkdir(exist_ok=True)
    with ThreadPoolExecutor(max_workers=4) as pool:
        rows = list(pool.map(fetch, SOURCES))
    MANIFEST.write_text(json.dumps(rows, indent=2) + '\n')
