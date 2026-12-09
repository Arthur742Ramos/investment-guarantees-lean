/-
Copyright (c) 2026 Arthur Freitas Ramos. Released under the Apache 2.0 license.
-/
module

public import InvestmentGuarantees.Pivotal
public import Mathlib.Tactic.TFAE

/-!
# Main results of Section 2.4

* `allocApprox_of_invApprox`: Proposition 2.5.
* `invApprox_iff_certainInvApprox`: Theorem 2.6.
* `bounded_of_certainInvApprox`: Theorem 2.9.
* `certainInvApprox_of_bounded`: Theorem 2.10.
* `corollary_2_11`: Corollary 2.11 (the three statements are equivalent).
* `invApprox_of_xcone`: Theorem 2.13.
* `boundedConfirming_iff_of_truthful`, `invApprox_iff_of_truthful`: the notions do not depend
  on the truthful payment rule (the role of Lemma 2.3 in the paper).

Every result is stated for an algorithm `x` that is weakly monotone, together with a payment
rule `p` such that `(x, p)` is truthful: the paper defines best responses (hence the investment
guarantee) for "some truthful mechanism `(x, p)`". Weak monotonicity is implied by
truthfulness (`Truthful.weaklyMonotone`), so the hypothesis `WeaklyMonotone x` is kept only to
mirror the paper's statements. Corollary 2.11 with weak monotonicity as the only hypothesis is
`InvestmentGuarantees.corollary_2_11_of_weaklyMonotone` (`InvestmentGuarantees.Implementability`).
-/

open Finset Function

@[expose] public section

namespace InvestmentGuarantees

set_option linter.unusedSectionVars false

variable {N O : Type} [Fintype N] [DecidableEq N] [Fintype O] {P : Problem N O}
  {x : Algorithm P} {p : PaymentRule N O} {β : ℝ}

/-- Proposition 2.5: a `β`-approximation for investment is a `β`-approximation for
allocation. -/
theorem allocApprox_of_invApprox (h : InvApprox x p β) : AllocApprox x β := by
  intro v hv A hA
  rcases isEmpty_or_nonempty N with hN | ⟨⟨n⟩⟩
  · have hw : ∀ a : N → O, welfare v a = 0 := fun a => by simp [welfare]
    have hopt : optWelfare v A = 0 := by
      apply le_antisymm
      · exact optWelfare_le v (x.feasible_nonempty hv hA) fun a _ => (hw a).le
      · obtain ⟨a, ha, hae⟩ := exists_optWelfare_eq v (x.feasible_nonempty hv hA)
        rw [← hae, hw]
    simp [algWelfare, hw, hopt]
  · let ω : InvestmentInstance P Unit Unit :=
      { prob := fun _ => 1
        prob_nonneg := fun _ => zero_le_one
        prob_sum := by simp
        investor := n
        value := fun _ _ => v n
        cost := fun _ => 0
        statusQuo := ⟨(), rfl⟩
        others := fun _ => v
        feas := fun _ => A
        value_mem := fun _ _ => hv n
        others_mem := fun _ m _ => hv m
        feas_mem := fun _ => hA }
    have key := h Unit Unit ω
    have hBR : ω.bestResponses x p = Set.univ := by
      ext j; simp [InvestmentInstance.bestResponses]
    have h1 : investmentWelfare x p ω = algWelfare x v A := by
      rw [investmentWelfare, hBR, Set.image_univ, Set.range_unique, csInf_singleton]
      simp [InvestmentInstance.algNetWelfare, InvestmentInstance.profile, ω]
    have h2 : optInvestmentWelfare ω = optWelfare v A := by
      rw [optInvestmentWelfare, Set.range_unique, csSup_singleton]
      simp [InvestmentInstance.optNetWelfare, InvestmentInstance.profile, ω]
    rwa [h1, h2] at key

/-- Lemma A.7: in a truthful mechanism, `x` is a `β`-approximation for certain investment iff
the threshold-free pivotal bound holds. -/
theorem certainInvApprox_iff_pivotalBound (hT : Truthful x p) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    CertainInvApprox x p β ↔ PivotalBound x p β :=
  ⟨pivotalBound_of_certain hβ0, fun h S J _ _ _ ω =>
    invApprox_of_pivotalBound hT hβ0 hβ1 h S J ω⟩

/-- **Theorem 2.6.** For any weakly monotone algorithm `x` (in a truthful mechanism `(x, p)`)
and any `β ∈ [0, 1]`, `x` is a `β`-approximation for investment iff it is a
`β`-approximation for certain investment. -/
theorem invApprox_iff_certainInvApprox (_hW : WeaklyMonotone x) (hT : Truthful x p)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : InvApprox x p β ↔ CertainInvApprox x p β :=
  ⟨fun h S J _ _ _ ω => h S J ω, fun h =>
    invApprox_of_pivotalBound hT hβ0 hβ1 (pivotalBound_of_certain hβ0 h)⟩

/-- **Theorem 2.9.** For any weakly monotone algorithm `x` (in a truthful mechanism `(x, p)`)
and any `β ∈ [0, 1]`, if `x` is a `β`-approximation for certain investment, then `x` has
`β`-bounded confirming externalities. -/
theorem bounded_of_certainInvApprox (_hW : WeaklyMonotone x) (_hT : Truthful x p)
    (hβ0 : 0 ≤ β) (_hβ1 : β ≤ 1) (h : CertainInvApprox x p β) :
    BoundedConfirmingExternalities x p β :=
  bounded_of_certain hβ0 h

/-- **Theorem 2.10.** For any weakly monotone algorithm `x` (in a truthful mechanism `(x, p)`)
and any `β ∈ [0, 1]`, if `x` has `β`-bounded confirming externalities, then `x` is a
`β`-approximation for certain investment. -/
theorem certainInvApprox_of_bounded (_hW : WeaklyMonotone x) (hT : Truthful x p)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (h : BoundedConfirmingExternalities x p β) :
    CertainInvApprox x p β :=
  (certainInvApprox_iff_pivotalBound hT hβ0 hβ1).2 (pivotalBound_of_bounded hT hβ0 h)

/-- **Corollary 2.11.** For any weakly monotone algorithm `x` (in a truthful mechanism
`(x, p)`) and any `β ∈ [0, 1]`, the following are equivalent:
1. `x` is a `β`-approximation for investment;
2. `x` is a `β`-approximation for certain investment;
3. `x` has `β`-bounded confirming externalities. -/
theorem corollary_2_11 (hW : WeaklyMonotone x) (hT : Truthful x p) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) :
    [InvApprox x p β, CertainInvApprox x p β, BoundedConfirmingExternalities x p β].TFAE := by
  tfae_have 1 ↔ 2 := invApprox_iff_certainInvApprox hW hT hβ0 hβ1
  tfae_have 2 → 3 := bounded_of_certainInvApprox hW hT hβ0 hβ1
  tfae_have 3 → 2 := certainInvApprox_of_bounded hW hT hβ0 hβ1
  tfae_finish

/-- **Theorem 2.13.** For any weakly monotone algorithm `x` (in a truthful mechanism `(x, p)`)
and any `β ∈ [0, 1]`, if `x` is XCONE and a `β`-approximation for allocation, then `x` is a
`β`-approximation for investment. -/
theorem invApprox_of_xcone (hW : WeaklyMonotone x) (hT : Truthful x p) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hX : XCONE x p) (hA : AllocApprox x β) : InvApprox x p β := by
  refine (invApprox_iff_certainInvApprox hW hT hβ0 hβ1).2
    (certainInvApprox_of_bounded hW hT hβ0 hβ1 ?_)
  intro v hv A hA' n w hw hc
  have := hA v hv A hA'
  have := hX v hv A hA' n w hw hc
  linarith

/-- Combining Theorem 2.13 with Proposition 2.5: for an XCONE algorithm the investment and
allocative guarantees coincide. -/
theorem invApprox_iff_allocApprox_of_xcone (hW : WeaklyMonotone x) (hT : Truthful x p)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hX : XCONE x p) : InvApprox x p β ↔ AllocApprox x β :=
  ⟨allocApprox_of_invApprox, invApprox_of_xcone hW hT hβ0 hβ1 hX⟩

/-- Definition 2.8 does not depend on the truthful payment rule (by Proposition 2.7). -/
theorem boundedConfirming_iff_of_truthful {p' : PaymentRule N O} (hW : WeaklyMonotone x)
    (hT : Truthful x p) (hT' : Truthful x p') :
    BoundedConfirmingExternalities x p β ↔ BoundedConfirmingExternalities x p' β := by
  constructor <;> intro h v hv A hA n w hw hc
  · rw [externality_eq_of_confirms hW hT' hv hA hw hc, ← externality_eq_of_confirms hW hT hv hA hw hc]
    exact h v hv A hA n w hw hc
  · rw [externality_eq_of_confirms hW hT hv hA hw hc, ← externality_eq_of_confirms hW hT' hv hA hw hc]
    exact h v hv A hA n w hw hc

/-- XCONE does not depend on the truthful payment rule (by Proposition 2.7). -/
theorem xcone_iff_of_truthful {p' : PaymentRule N O} (hW : WeaklyMonotone x)
    (hT : Truthful x p) (hT' : Truthful x p') : XCONE x p ↔ XCONE x p' := by
  constructor <;> intro h v hv A hA n w hw hc
  · rw [externality_eq_of_confirms hW hT' hv hA hw hc, ← externality_eq_of_confirms hW hT hv hA hw hc]
    exact h v hv A hA n w hw hc
  · rw [externality_eq_of_confirms hW hT hv hA hw hc, ← externality_eq_of_confirms hW hT' hv hA hw hc]
    exact h v hv A hA n w hw hc

/-- The investment guarantee of a weakly monotone algorithm is the same in every truthful
mechanism that uses it (the conclusion the paper draws from Lemma 2.3). -/
theorem invApprox_iff_of_truthful {p' : PaymentRule N O} (hW : WeaklyMonotone x)
    (hT : Truthful x p) (hT' : Truthful x p') (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    InvApprox x p β ↔ InvApprox x p' β := by
  have h1 : InvApprox x p β ↔ BoundedConfirmingExternalities x p β :=
    (corollary_2_11 hW hT hβ0 hβ1).out 1 3
  have h2 : InvApprox x p' β ↔ BoundedConfirmingExternalities x p' β :=
    (corollary_2_11 hW hT' hβ0 hβ1).out 1 3
  rw [h1, h2]
  exact boundedConfirming_iff_of_truthful hW hT hT'

end InvestmentGuarantees
