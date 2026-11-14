"""Render and install the local film and poster into the browser experience."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
subprocess.run([
    sys.executable, "-m", "manim", "-qh", "--fps", "30", "-o", "memory",
    str(ROOT / "scripts" / "memory_film.py"), "MemoryFilm",
], cwd=ROOT, check=True)
source = ROOT / "media" / "videos" / "memory_film" / "1080p30" / "memory.mp4"
target = ROOT / "memory-lab" / "media" / "memory.mp4"
target.parent.mkdir(exist_ok=True)
subprocess.run(["ffmpeg", "-y", "-i", str(source), "-c", "copy", "-movflags", "+faststart", str(target)], check=True)
subprocess.run(["ffmpeg", "-y", "-ss", "4", "-i", str(target), "-frames:v", "1", "-update", "1", str(ROOT / "memory-lab" / "assets" / "film-poster.png")], check=True)
print(f"Film installed: {target}")
