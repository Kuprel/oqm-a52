#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build A52
audit=$(lake env lean Audit.lean) || { printf '%s\n' "$audit" >&2; exit 1; }
printf '%s\n' "$audit"
# Keep the original sixteen exact reports and check both new endpoints.
# Audit.lean checks the allowed subset for every declaration in the project.
for name in $(awk '/^#print axioms / {print $3}' Audit.lean | head -n 16) \
            A52.implemented_fixed_minimum A52.local_fixed_minimum; do
    line="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if ! printf '%s\n' "$audit" | grep -Fxq "$line"; then
        echo "Unexpected dependency report for $name" >&2
        exit 1
    fi
done
replay=$(lake env leanchecker -v A52 2>&1) || { printf '%s\n' "$replay" >&2; exit 1; }
printf '%s\n' "$replay"
count=0
for path in A52.lean A52/*.lean; do
    name=$(printf '%s' "${path%.lean}" | tr '/' '.')
    for action in auditing replaying; do
        case "$action" in
            auditing) log=$audit ;;
            replaying) log=$replay ;;
        esac
        if ! printf '%s\n' "$log" | grep -Fxq "$action $name"; then
            echo "Missing $action report for $name" >&2
            exit 1
        fi
    done
    count=$((count+1))
done
echo "Axiom audit and kernel replay passed for $count modules."
