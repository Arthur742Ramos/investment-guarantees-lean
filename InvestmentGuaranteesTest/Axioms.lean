/-
Copyright (c) 2026 Arthur Freitas Ramos. Released under the Apache 2.0 license.
-/
module

import InvestmentGuarantees
import Solution

/-!
# Axiom audit

Every public theorem of the library, and every Comparator statement proved in `Solution.lean`,
depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound` (no
`sorryAx`, no custom axioms). `#guard_msgs` makes the build fail if the reported axiom set
changes.
-/

/-- info: 'InvestmentGuarantees.Truthful.weaklyMonotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.Truthful.weaklyMonotone

/-- info: 'InvestmentGuarantees.Truthful.payment_eq_of_outcome_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.Truthful.payment_eq_of_outcome_eq

/-- info: 'InvestmentGuarantees.externality_eq_of_confirms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.externality_eq_of_confirms

/-- info: 'InvestmentGuarantees.algWelfare_update_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.algWelfare_update_sub

/-- info: 'InvestmentGuarantees.pivotalBound_of_certain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.pivotalBound_of_certain

/-- info: 'InvestmentGuarantees.invApprox_of_pivotalBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.invApprox_of_pivotalBound

/-- info: 'InvestmentGuarantees.bounded_of_certain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.bounded_of_certain

/-- info: 'InvestmentGuarantees.pivotalBound_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.pivotalBound_of_bounded

/-- info: 'InvestmentGuarantees.allocApprox_of_invApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.allocApprox_of_invApprox

/-- info: 'InvestmentGuarantees.certainInvApprox_iff_pivotalBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.certainInvApprox_iff_pivotalBound

/-- info: 'InvestmentGuarantees.invApprox_iff_certainInvApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.invApprox_iff_certainInvApprox

/-- info: 'InvestmentGuarantees.bounded_of_certainInvApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.bounded_of_certainInvApprox

/-- info: 'InvestmentGuarantees.certainInvApprox_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.certainInvApprox_of_bounded

/-- info: 'InvestmentGuarantees.corollary_2_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.corollary_2_11

/-- info: 'InvestmentGuarantees.invApprox_of_xcone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.invApprox_of_xcone

/-- info: 'InvestmentGuarantees.invApprox_iff_allocApprox_of_xcone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.invApprox_iff_allocApprox_of_xcone

/-- info: 'InvestmentGuarantees.boundedConfirming_iff_of_truthful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.boundedConfirming_iff_of_truthful

/-- info: 'InvestmentGuarantees.xcone_iff_of_truthful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.xcone_iff_of_truthful

/-- info: 'InvestmentGuarantees.invApprox_iff_of_truthful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.invApprox_iff_of_truthful

/-- info: 'InvestmentGuarantees.SinglePlayer.rect_ineq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.SinglePlayer.rect_ineq

/-- info: 'InvestmentGuarantees.SinglePlayer.upset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.SinglePlayer.upset

/-- info: 'InvestmentGuarantees.SinglePlayer.exists_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.SinglePlayer.exists_threshold

/-- info: 'InvestmentGuarantees.SinglePlayer.rect_J' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.SinglePlayer.rect_J

/-- info: 'InvestmentGuarantees.SinglePlayer.stair_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.SinglePlayer.stair_move

/-- info: 'InvestmentGuarantees.SinglePlayer.potential_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.SinglePlayer.potential_move

/-- info: 'InvestmentGuarantees.SinglePlayer.potential_eq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.SinglePlayer.potential_eq_of_le

/-- info: 'InvestmentGuarantees.SinglePlayer.potential_subgrad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.SinglePlayer.potential_subgrad

/-- info: 'InvestmentGuarantees.SinglePlayer.exists_potential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.SinglePlayer.exists_potential

/-- info: 'InvestmentGuarantees.WeaklyMonotone.wmon_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.WeaklyMonotone.wmon_choice

/-- info: 'InvestmentGuarantees.truthful_truthfulPayment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.truthful_truthfulPayment

/-- info: 'InvestmentGuarantees.weaklyMonotone_iff_exists_truthful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.weaklyMonotone_iff_exists_truthful

/-- info: 'InvestmentGuarantees.corollary_2_11_of_weaklyMonotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.corollary_2_11_of_weaklyMonotone

/-- info: 'InvestmentGuarantees.Knapsack.truthful_thresholdPayment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.Knapsack.truthful_thresholdPayment

/-- info: 'InvestmentGuarantees.Knapsack.weaklyMonotone_iff_exists_truthful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.Knapsack.weaklyMonotone_iff_exists_truthful

/-- info: 'InvestmentGuarantees.Knapsack.corollary_2_11_knapsack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.Knapsack.corollary_2_11_knapsack

/-- info: 'InvestmentGuarantees.Knapsack.TieBreaking.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.Knapsack.TieBreaking.nonempty

/-- info: 'InvestmentGuarantees.Knapsack.satisficing_allocApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.Knapsack.satisficing_allocApprox

/-- info: 'InvestmentGuarantees.Knapsack.satisficing_weaklyMonotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.Knapsack.satisficing_weaklyMonotone

/-- info: 'InvestmentGuarantees.Knapsack.satisficing_truthful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.Knapsack.satisficing_truthful

/-- info: 'InvestmentGuarantees.Knapsack.TableI.tableI_welfare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.Knapsack.TableI.tableI_welfare

/-- info: 'InvestmentGuarantees.Knapsack.TableI.tableI_thresholdPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.Knapsack.TableI.tableI_thresholdPrice

/-- info: 'InvestmentGuarantees.Knapsack.TableI.tableI_ratio_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.Knapsack.TableI.tableI_ratio_tendsto

/-- info: 'InvestmentGuarantees.Knapsack.TableI.tableI_ratio_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.Knapsack.TableI.tableI_ratio_small

/-- info: 'InvestmentGuarantees.Knapsack.TableI.satisficing_not_invApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.Knapsack.TableI.satisficing_not_invApprox

/-- info: 'InvestmentGuarantees.Knapsack.TableI.tight_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.Knapsack.TableI.tight_instance

/-- info: 'InvestmentGuarantees.Knapsack.TableI.satisficing_allocativeGuarantee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.Knapsack.TableI.satisficing_allocativeGuarantee

/-- info: 'InvestmentGuarantees.Knapsack.TableI.invApprox_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.Knapsack.TableI.invApprox_zero

/-- info: 'InvestmentGuarantees.Knapsack.TableI.satisficing_investmentGuarantee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms InvestmentGuarantees.Knapsack.TableI.satisficing_investmentGuarantee

/-- info: 'akllm_lemma_2_2_weaklyMonotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_lemma_2_2_weaklyMonotone

/-- info: 'akllm_lemma_2_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_lemma_2_2

/-- info: 'akllm_proposition_2_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_proposition_2_5

/-- info: 'akllm_proposition_2_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_proposition_2_7

/-- info: 'akllm_theorem_2_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_theorem_2_6

/-- info: 'akllm_theorem_2_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_theorem_2_9

/-- info: 'akllm_theorem_2_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_theorem_2_10

/-- info: 'akllm_corollary_2_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_corollary_2_11

/-- info: 'akllm_corollary_2_11_weaklyMonotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_corollary_2_11_weaklyMonotone

/-- info: 'akllm_theorem_2_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_theorem_2_13

/-- info: 'akllm_invApprox_payment_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_invApprox_payment_invariant

/-- info: 'akllm_knapsack_threshold_truthful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_knapsack_threshold_truthful

/-- info: 'akllm_corollary_2_11_knapsack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_corollary_2_11_knapsack

/-- info: 'akllm_satisficing_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_satisficing_monotone

/-- info: 'akllm_satisficing_truthful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_satisficing_truthful

/-- info: 'akllm_satisficing_allocApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_satisficing_allocApprox

/-- info: 'akllm_satisficing_allocativeGuarantee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_satisficing_allocativeGuarantee

/-- info: 'akllm_tableI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_tableI

/-- info: 'akllm_tableI_thresholdPrice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_tableI_thresholdPrice

/-- info: 'akllm_tableI_ratio_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_tableI_ratio_tendsto

/-- info: 'akllm_satisficing_not_invApprox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_satisficing_not_invApprox

/-- info: 'akllm_satisficing_investmentGuarantee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms akllm_satisficing_investmentGuarantee
