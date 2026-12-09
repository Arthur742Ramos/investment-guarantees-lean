#!/usr/bin/env bash
# Fails if a library, test or solution source contains `sorry`, `admit`, or declares an axiom
# (outside comments and the axiom-audit messages). Challenge.lean is excluded: its `sorry`s are
# the intentional placeholders of the Comparator challenge format.
set -euo pipefail
cd "$(dirname "$0")/.."
if grep -rnwE 'sorry|admit|axiom' InvestmentGuarantees InvestmentGuarantees.lean \
    InvestmentGuaranteesTest InvestmentGuaranteesTest.lean Solution.lean --include='*.lean' \
   | grep -vE '^\S+:[0-9]+:\s*(--|/-|\*)' \
   | grep -vE 'depends on axioms|#print axioms|Axiom audit|axiom set|custom axioms|standard axioms|no axiom'; then
  echo "found forbidden token" >&2; exit 1
fi
if grep -rnE '^\s*(@\[[^]]*\]\s*)?(private\s+|public\s+)?axiom\s' --include='*.lean' . --exclude-dir=.lake; then
  echo "found axiom declaration" >&2; exit 1
fi
echo "ok: no sorry/admit/axiom declarations"
