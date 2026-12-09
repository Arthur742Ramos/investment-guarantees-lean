/-
Copyright (c) 2026 Arthur Freitas Ramos. Released under the Apache 2.0 license.
-/
module

public import InvestmentGuarantees

/-!
# Comparator solution

Proofs of the statements of `Challenge.lean` from the public library. The statement-bearing
definitions come from the library (`InvestmentGuarantees.Basic`,
`InvestmentGuarantees.Knapsack.Defs`); Comparator checks that they coincide, value included,
with the copies in `Challenge.lean`.
-/

/-! ## Statements

Every statement below is proved in `Solution.lean` from the library. -/

open InvestmentGuarantees InvestmentGuarantees.Knapsack InvestmentGuarantees.Knapsack.TableI

set_option linter.unusedSectionVars false

section General

variable {N O : Type} [Fintype N] [DecidableEq N] [Fintype O] {P : Problem N O}
  {x : Algorithm P} {p : PaymentRule N O} {β : ℝ}

/-- Lemma 2.2, easy direction: a truthful mechanism has a weakly monotone algorithm. -/
public theorem akllm_lemma_2_2_weaklyMonotone (hT : Truthful x p) : WeaklyMonotone x := by
  exact Truthful.weaklyMonotone hT

/-- **Lemma 2.2** (Lavi, Mu'alem and Nisan 2003; Saks and Yu 2005): an algorithm is weakly
monotone iff some payment rule makes it truthful. -/
public theorem akllm_lemma_2_2 : WeaklyMonotone x ↔ ∃ p : PaymentRule N O, Truthful x p := by
  exact InvestmentGuarantees.weaklyMonotone_iff_exists_truthful

/-- Proposition 2.5: a `β`-approximation for investment is a `β`-approximation for
allocation. -/
public theorem akllm_proposition_2_5 (h : InvApprox x p β) : AllocApprox x β := by
  exact allocApprox_of_invApprox h

/-- Proposition 2.7: the externality of a confirming change is
`∑ₘ vₘ · [xₘ(ṽₙ, v₋ₙ, A) - xₘ(v, A)]`. -/
public theorem akllm_proposition_2_7 (hW : WeaklyMonotone x) (hT : Truthful x p)
    {v : Profile N O} (hv : v ∈ P.Dom) {A : Set (N → O)} (hA : A ∈ P.feasible) {n : N}
    {w : O → ℝ} (hw : w ∈ P.Values n) (hc : Confirms (v n) w (x.toFun v A n)) :
    externality x p n w v A
      = welfare v (x.toFun (Function.update v n w) A) - welfare v (x.toFun v A) := by
  exact externality_eq_of_confirms hW hT hv hA hw hc

/-- Theorem 2.6: investment under uncertainty has the same guarantee as certain investment. -/
public theorem akllm_theorem_2_6 (hW : WeaklyMonotone x) (hT : Truthful x p) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) : InvApprox x p β ↔ CertainInvApprox x p β := by
  exact invApprox_iff_certainInvApprox hW hT hβ0 hβ1

/-- Theorem 2.9. -/
public theorem akllm_theorem_2_9 (hW : WeaklyMonotone x) (hT : Truthful x p) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (h : CertainInvApprox x p β) : BoundedConfirmingExternalities x p β := by
  exact bounded_of_certainInvApprox hW hT hβ0 hβ1 h

/-- Theorem 2.10. -/
public theorem akllm_theorem_2_10 (hW : WeaklyMonotone x) (hT : Truthful x p) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (h : BoundedConfirmingExternalities x p β) : CertainInvApprox x p β := by
  exact certainInvApprox_of_bounded hW hT hβ0 hβ1 h

/-- **Corollary 2.11.** For a weakly monotone algorithm `x` in a truthful mechanism `(x, p)` and
`β ∈ [0, 1]`, the following are equivalent: `x` is a `β`-approximation for investment; `x` is a
`β`-approximation for certain investment; `x` has `β`-bounded confirming externalities. -/
public theorem akllm_corollary_2_11 (hW : WeaklyMonotone x) (hT : Truthful x p) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) :
    [InvApprox x p β, CertainInvApprox x p β, BoundedConfirmingExternalities x p β].TFAE := by
  exact corollary_2_11 hW hT hβ0 hβ1

/-- **Corollary 2.11, as stated in the paper**: weak monotonicity is the only hypothesis on
`x`. The paper defines the investment notions through "some truthful mechanism `(x, p)`"; here
such a payment rule exists, and for every one of them the three statements are equivalent:
`x` is a `β`-approximation for investment; `x` is a `β`-approximation for certain investment;
`x` has `β`-bounded confirming externalities. -/
public theorem akllm_corollary_2_11_weaklyMonotone (hW : WeaklyMonotone x) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) :
    (∃ p : PaymentRule N O, Truthful x p) ∧ ∀ p : PaymentRule N O, Truthful x p →
      [InvApprox x p β, CertainInvApprox x p β, BoundedConfirmingExternalities x p β].TFAE := by
  exact corollary_2_11_of_weaklyMonotone hW hβ0 hβ1

/-- Theorem 2.13: XCONE and a `β`-approximation for allocation give a `β`-approximation for
investment. -/
public theorem akllm_theorem_2_13 (hW : WeaklyMonotone x) (hT : Truthful x p) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hX : XCONE x p) (hA : AllocApprox x β) : InvApprox x p β := by
  exact invApprox_of_xcone hW hT hβ0 hβ1 hX hA

/-- The investment guarantee does not depend on the truthful payment rule (Lemma 2.3's
consequence in the paper). -/
public theorem akllm_invApprox_payment_invariant {p' : PaymentRule N O} (hW : WeaklyMonotone x)
    (hT : Truthful x p) (hT' : Truthful x p') (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    InvApprox x p β ↔ InvApprox x p' β := by
  exact invApprox_iff_of_truthful hW hT hT' hβ0 hβ1

end General

section KnapsackStatements

variable {N : Type} [Fintype N] [DecidableEq N]

/-- Lemma 2.2 for the knapsack problem: a weakly monotone algorithm is truthful with threshold
payments. -/
public theorem akllm_knapsack_threshold_truthful {x : Algorithm (problem N)}
    (hW : WeaklyMonotone x) : Truthful x (thresholdPayment x) := by
  exact truthful_thresholdPayment hW

/-- Corollary 2.11 for the knapsack problem, with weak monotonicity as the only hypothesis. -/
public theorem akllm_corollary_2_11_knapsack {x : Algorithm (problem N)}
    (hW : WeaklyMonotone x) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    [InvApprox x (thresholdPayment x) β, CertainInvApprox x (thresholdPayment x) β,
      BoundedConfirmingExternalities x (thresholdPayment x) β].TFAE := by
  exact corollary_2_11_knapsack hW hβ0 hβ1

/-- Section 1.1: the satisficing algorithm is (weakly) monotone, for every tie-breaking rule. -/
public theorem akllm_satisficing_monotone (T : TieBreaking N) :
    WeaklyMonotone (satisficing T) := by
  exact satisficing_weaklyMonotone T

/-- Section 1.1: its threshold auction is truthful. -/
public theorem akllm_satisficing_truthful (T : TieBreaking N) :
    Truthful (satisficing T) (thresholdPayment (satisficing T)) := by
  exact satisficing_truthful T

/-- Section 1.1: its allocative guarantee is at least 99%, for any number of bidders. -/
public theorem akllm_satisficing_allocApprox (T : TieBreaking N) :
    AllocApprox (satisficing T) (99 / 100) := by
  exact satisficing_allocApprox T

end KnapsackStatements

/-- Section 1.1: on the three-bidder knapsack problem the allocative guarantee is exactly 99%. -/
public theorem akllm_satisficing_allocativeGuarantee (T : TieBreaking (Fin 3)) :
    IsGreatest {β : ℝ | 0 ≤ β ∧ β ≤ 1 ∧ AllocApprox (satisficing T) β} (99 / 100) := by
  exact satisficing_allocativeGuarantee T

/-- Table I: in every truthful mechanism on the satisficing algorithm, investing is the unique
best response, selfish investment yields net welfare `2ε`, and the optimum is `1 + 2ε`. -/
public theorem akllm_tableI (T : TieBreaking (Fin 3)) {p : PaymentRule (Fin 3) Bool}
    (hT : Truthful (satisficing T) p) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (ω ε hε0.le).bestResponses (satisficing T) p = {true} ∧
      investmentWelfare (satisficing T) p (ω ε hε0.le) = 2 * ε ∧
      optInvestmentWelfare (ω ε hε0.le) = 1 + 2 * ε := by
  exact tableI_welfare T hT ε hε0 hε1

/-- Table I: bidder `A`'s threshold price before investing is `0`. -/
public theorem akllm_tableI_thresholdPrice (T : TieBreaking (Fin 3)) (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) : thresholdPayment (satisficing T) (prof (vals ε)) A 0 = 0 := by
  exact tableI_thresholdPrice T ε hε0 hε1

/-- Table I: the welfare ratio `2ε / (1 + 2ε)` tends to `0` as `ε → 0⁺`. -/
public theorem akllm_tableI_ratio_tendsto :
    Filter.Tendsto (fun ε : ℝ => 2 * ε / (1 + 2 * ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  exact tableI_ratio_tendsto

/-- Section 1.1: the satisficing algorithm is not a `β`-approximation for investment for any
`β > 0`, in any truthful mechanism. -/
public theorem akllm_satisficing_not_invApprox (T : TieBreaking (Fin 3))
    {p : PaymentRule (Fin 3) Bool} (hT : Truthful (satisficing T) p) {β : ℝ} (hβ : 0 < β) :
    ¬ InvApprox (satisficing T) p β := by
  exact satisficing_not_invApprox T hT hβ

/-- Section 1.1: the investment guarantee of the satisficing algorithm is exactly `0`. -/
public theorem akllm_satisficing_investmentGuarantee (T : TieBreaking (Fin 3))
    {p : PaymentRule (Fin 3) Bool} (hT : Truthful (satisficing T) p) :
    IsGreatest {β : ℝ | 0 ≤ β ∧ β ≤ 1 ∧ InvApprox (satisficing T) p β} 0 := by
  exact satisficing_investmentGuarantee T hT
