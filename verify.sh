#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env lean --version
lake build A52
lake env lean CheckImplementation.lean
echo "Diagnostic driver type-checked."
audit=$(lake env lean Audit.lean) || { printf '%s\n' "$audit" >&2; exit 1; }
printf '%s\n' "$audit"
# Retain the original sixteen exact axiom checks and the implementation results.
# Audit.lean also checks the allowed subset for every library declaration.
for name in $(awk '/^#print axioms / {print $3}' Audit.lean | head -n 16) \
            A52.implemented_fixed_minimum A52.local_fixed_minimum \
            A52.paper_fixed_minimum A52.paper_local A52.catalogue; do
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
# Load the dependency graph separately and replay it without any preloaded library.
lake env lean --run DependencyAudit.lean
echo "Axiom audit and kernel replay passed for $count modules."
