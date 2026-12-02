#!/usr/bin/env bash
# Build exact local sources in a new remote directory; never reuse project oleans.
set -euo pipefail
cd "$(dirname "$0")"
host=${LEAN_HOST:-ubuntu@linuxbox}
log=${1:-replay.log}
remote=$(ssh -o BatchMode=yes "$host" 'mktemp -d "$HOME/fractals-work/replay-XXXXXXXX"')
printf 'Isolated workspace: %s:%s\n' "$host" "$remote"
rsync -a --mkpath Fractals/ "$host:$remote/src/Fractals/"
scp -q Audit.lean "$host:$remote/src/Audit.lean"
ssh -o BatchMode=yes "$host" bash -s -- "$remote" <<'REMOTE' | tee "$log"
set -euo pipefail
cd "$1"
source "$HOME/fractals-work/lean/env.sh"
mkdir -p build/Fractals
export LEAN_PATH="$PWD/build:$LEAN_PATH"
lean --version
sha256sum src/Fractals/*.lean src/Audit.lean
for name in Takagi Slices Assouad Certificate CertData Main Copies LevelSet AssouadLower Gap LevelDim FormulaCover Formula Porous Shadows; do
  echo "== Fractals/$name"
  lean -o "build/Fractals/$name.olean" -i "build/Fractals/$name.ilean" "src/Fractals/$name.lean"
done
lean src/Audit.lean
echo 'REPLAY COMPLETE'
REMOTE
