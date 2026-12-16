#!/bin/sh
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake env lean --version
lake build A52
audit=$(lake env lean Audit.lean)
printf '%s\n' "$audit"
for name in rel_linear cancel pair_linear moment_error signal_error bias halve signs_quadratic learn_risk robust read_stable born physical_eq cost_le failure_bound fixed_minimum; do
    line="'A52.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if ! printf '%s\n' "$audit" | grep -Fx "$line" >/dev/null; then
        echo "Unexpected dependency report for A52.$name" >&2
        exit 1
    fi
done
lake env leanchecker -v A52
echo 'All sixteen dependency checks and the A52 kernel replay passed.'
