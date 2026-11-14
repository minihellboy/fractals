#!/bin/sh
# Makes the three silent videos of the overview page from the film: a small copy of the whole film
# and two short loops.
# Run from the repository root after the film has been rendered: sh scripts/make_clips.sh
set -e
film=memory-lab/media/memory.mp4
out=memory-lab/media/clips
mkdir -p "$out"
crop="crop=690:690:156:202,scale=480:480"
cut() { # name, start, length, poster time within the clip
  ffmpeg -v error -y -ss "$2" -t "$3" -i "$film" -vf "$crop" -an -c:v libopenh264 -b:v 900k -pix_fmt yuv420p -movflags +faststart "$out/$1.mp4"
  ffmpeg -v error -y -ss "$4" -i "$out/$1.mp4" -frames:v 1 -q:v 4 "$out/$1.jpg"
}
# the whole film at a size that suits a tile
ffmpeg -v error -y -i "$film" -vf "scale=640:360" -an -c:v libopenh264 -b:v 450k -pix_fmt yuv420p -movflags +faststart "$out/film.mp4"
cut forbidden 28.5 18 14
cut rome 72 13.5 5
ls -l "$out"
