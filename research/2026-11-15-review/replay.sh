#!/usr/bin/env bash
# Independent review: fresh project oleans, exact source hashes, installed Mathlib dependencies.
set -euo pipefail
cd "$(dirname "$0")/../../lean"
target_host=ubuntu@linuxbox
review_remote=$(ssh -o BatchMode=yes -o StrictHostKeyChecking=yes "$target_host" 'mktemp -d "$HOME/fractals-work/review-XXXXXXXX"')
printf 'Review directory: %s:%s\n' "$target_host" "$review_remote"
rsync -a --mkpath Fractals/ "$target_host:$review_remote/src/Fractals/"
ssh -o BatchMode=yes -o StrictHostKeyChecking=yes "$target_host" bash -s -- "$review_remote" <<'REMOTE'
set -euo pipefail
cd "$1"
source "$HOME/fractals-work/lean/env.sh"
mkdir -p build/Fractals/Profile
export LEAN_PATH="$PWD/build:$LEAN_PATH"
lean --version
for name in Takagi Assouad Shadows Profile/Gauge Profile/Cantor Profile/Blocks Profile/OpenSys Profile/Main Profile/Classification Profile/Positive TenTransitions ExpSums TwoMap; do
  sha256sum "src/Fractals/$name.lean"
  echo "== $name"
  lean -o "build/Fractals/$name.olean" -i "build/Fractals/$name.ilean" "src/Fractals/$name.lean"
done
echo 'FRESH REVIEW REPLAY COMPLETE'
REMOTE
