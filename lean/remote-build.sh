#!/bin/sh
# Usage: ./build.sh <tag> <File.lean>...   (paths relative to src/)
cd "$(dirname "$0")"
. ./env.sh
tag=$1; shift
out="build-$tag"
export LEAN_PATH="$LEAN_PATH:$PWD/$out"
status=0
for f in "$@"; do
  mod=${f%.lean}
  mkdir -p "$out/$(dirname "$mod")"
  echo "== $f"
  if ! nice -n 5 lean -o "$out/$mod.olean" -i "$out/$mod.ilean" "src/$f"; then status=1; echo "== FAILED $f"; break; fi
done
exit $status
