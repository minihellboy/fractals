#!/bin/sh
# A bound for the Takagi graph (b = 2) that holds for every ratio a in [from, to].
# The interval is cut into pieces of width `step`; each piece gets one run of slicecert.
#   ./sweep.sh from to step [threads]  >> results/takagi_sweep.tsv
# Columns of the output: a_lo, a_hi, bound for the rate, bound for the Assouad dimension,
# number of cells, number of steps.
cd "$(dirname "$0")"
from=$1; to=$2; step=$3; export OMP_NUM_THREADS=${4:-12}
n=$(awk -v f="$from" -v t="$to" -v s="$step" 'BEGIN { printf "%d", (t - f) / s + 0.5 }')
k=0
while [ "$k" -lt "$n" ]; do
  lo=$(awk -v f="$from" -v s="$step" -v k="$k" 'BEGIN { printf "%.5f", f + k * s }')
  hi=$(awk -v f="$from" -v s="$step" -v k="$k" 'BEGIN { printf "%.5f", f + (k + 1) * s }')
  # Cells of tilt of width about 0.0016 and cells of height of width about 0.0006. Where that
  # would give more than 6 * 10^6 cells (a near 1/2 or near 1), both numbers are made smaller.
  set -- $(awk -v a="$lo" -v b="$hi" 'BEGIN { T = 1 / (2 * a - 1); Z = 1 / (2 * (1 - b)) + T; kt = 2 * T / 0.0016; kz = Z / 0.0006;
    f = sqrt(6e6 / (kt * kz)); if (f < 1) { kt *= f; kz *= f }; printf "%d %d", kt + 1, kz + 1 }')
  kt=$1; kz=$2
  nice -n 5 ./slicecert takagi 2 "$lo" "$hi" "$kt" "$kz" 3000 | awk '/^RESULT/ { print $4 "\t" $5 "\t" $6 "\t" $7 "\t" $8 "\t" $9 }'
  k=$((k + 1))
done
