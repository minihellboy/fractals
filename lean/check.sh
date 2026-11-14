#!/bin/sh
# Compile Lean files of this directory on the machine that has Lean and Mathlib.
#   ./check.sh <tag> <File.lean> [<File.lean> ...]
# The files are compiled in the order given. <tag> names the build directory on that machine,
# so that two people can compile at the same time. Imports between our own files work when the
# imported file is compiled first, in the same call or in an earlier call with the same tag.
set -e
cd "$(dirname "$0")"
HOST=${LEAN_HOST:-ubuntu@linuxbox}
tag=$1; shift
rsync -a --exclude 'build*' ./ "$HOST:fractals-work/lean/src/"
ssh -o BatchMode=yes "$HOST" "cd fractals-work/lean && ./build.sh $tag $*"
