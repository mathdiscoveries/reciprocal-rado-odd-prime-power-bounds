#!/bin/bash
# Usage: verify.sh TAG
# Axiom gate: elaborates Verify.lean (its #print axioms lines) after the
# library is built, and exits non-zero unless every printed footprint is
# exactly {propext, Classical.choice, Quot.sound} and the expected number of
# footprints was printed. Logs and exit codes land next to compile.sh's.
R=/Users/tyler/labs/e2e-v1/.runs/pod-reciprocal-rado-odd-prime-power-bou-theorist/lean
TAG=$1
WANT=2
cd /Users/tyler/labs/e2e-v1/pods/reciprocal-rado-odd-prime-power-bounds/lean || exit 2
mkdir -p "$R/$TAG"
cp ReciprocalRadoOddPrimePowerBounds/Verify.lean ReciprocalRadoOddPrimePowerBounds.lean "$R/$TAG/"
date -u > "$R/$TAG/start"
lake build ReciprocalRadoOddPrimePowerBounds > "$R/$TAG-build.log" 2>&1
brc=$?
lake env lean ReciprocalRadoOddPrimePowerBounds/Verify.lean > "$R/$TAG.log" 2>&1
lrc=$?
n=$(grep -c "depends on axioms" "$R/$TAG.log")
bad=$(grep "depends on axioms" "$R/$TAG.log" | grep -v "depends on axioms: \[propext, Classical.choice, Quot.sound\]$" | wc -l | tr -d ' ')
sorry=$(grep -c "sorryAx\|does not depend on any axioms" "$R/$TAG.log")
rc=0
[ "$brc" -eq 0 ] || rc=1
[ "$lrc" -eq 0 ] || rc=1
[ "$n" -eq "$WANT" ] || rc=1
[ "$bad" -eq 0 ] || rc=1
[ "$sorry" -eq 0 ] || rc=1
echo "build=$brc lean=$lrc footprints=$n/$WANT off_list=$bad sorry_or_none=$sorry" >> "$R/$TAG.log"
echo "exit=$rc" > "$R/$TAG.exit"
date -u >> "$R/$TAG/start"
exit $rc
