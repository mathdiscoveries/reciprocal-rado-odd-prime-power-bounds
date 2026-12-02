#!/bin/bash
# Usage: compile.sh TAG
# Builds Sanity and OddUpper (and Spec as a dependency) with lake, snapshotting
# the sources compiled. Logs and exit codes land next to this script.
R=/Users/tyler/labs/e2e-v1/.runs/pod-reciprocal-rado-odd-prime-power-bou-theorist/lean
TAG=$1
cd /Users/tyler/labs/e2e-v1/pods/reciprocal-rado-odd-prime-power-bounds/lean || exit 2
mkdir -p "$R/$TAG"
cp ReciprocalRadoOddPrimePowerBounds/Spec.lean ReciprocalRadoOddPrimePowerBounds/Sanity.lean \
   ReciprocalRadoOddPrimePowerBounds/OddUpper.lean "$R/$TAG/"
date -u > "$R/$TAG/start"
lake build ReciprocalRadoOddPrimePowerBounds.Spec ReciprocalRadoOddPrimePowerBounds.Sanity \
  ReciprocalRadoOddPrimePowerBounds.OddUpper > "$R/$TAG.log" 2>&1
rc=$?
echo "exit=$rc" > "$R/$TAG.exit"
# The frozen one-split statements, a separate target with its own exit file
# so a failure there never masks the OddUpper result above.
if [ -f ReciprocalRadoOddPrimePowerBounds/SplitSpec.lean ]; then
  cp ReciprocalRadoOddPrimePowerBounds/SplitSpec.lean "$R/$TAG/"
  lake build ReciprocalRadoOddPrimePowerBounds.SplitSpec > "$R/$TAG-splitspec.log" 2>&1
  echo "exit=$?" > "$R/$TAG-splitspec.exit"
fi
date -u >> "$R/$TAG/start"
exit $rc
