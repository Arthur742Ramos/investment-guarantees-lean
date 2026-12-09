/-
Copyright (c) 2026 Arthur Freitas Ramos. Released under the Apache 2.0 license.
-/
module

public import InvestmentGuarantees.Main
public import InvestmentGuarantees.SinglePlayer

/-!
# Lemma 2.2 (both directions) and Corollary 2.11 with weak monotonicity alone

* `truthfulPayment x`: a payment rule built from the single-bidder potential of
  `InvestmentGuarantees.SinglePlayer`. Bidder `n` pays `vₙ · xₙ(v, A) - Uₙ(vₙ)`, where `Uₙ` is the
  potential of the choice function `w ↦ xₙ(w, v₋ₙ, A)` on `Vₙ`.
* `truthful_truthfulPayment`: for every weakly monotone algorithm `(x, truthfulPayment x)` is
  truthful. This is the existence direction of Lemma 2.2, which the paper cites from Saks and Yu
  (2005) and Lavi, Mu'alem and Nisan (2003); here it is proved for every problem of
  Section 2.1 (values in a product of nonempty closed intervals of `[0, ∞)`, bounded or not,
  possibly single points).
* `weaklyMonotone_iff_exists_truthful`: **Lemma 2.2**, an algorithm is weakly monotone iff some
  payment rule makes it truthful.
* `corollary_2_11_of_weaklyMonotone`: **Corollary 2.11** with weak monotonicity as the only
  hypothesis on `x`. A truthful payment rule exists, and for every truthful payment rule the
  three conditions are equivalent. Since the paper defines the investment guarantee through
  "some truthful mechanism `(x, p)`", this is the paper's statement.
-/

open Finset Function

@[expose] public section

namespace InvestmentGuarantees

set_option linter.unusedSectionVars false

variable {N O : Type} [Fintype N] [DecidableEq N] {P : Problem N O}

/-- Bidder `n`'s choice function at `(v₋ₙ, A)`: the outcome `xₙ(w, v₋ₙ, A)` as a function of
`n`'s report `w`. -/
def Algorithm.choice (x : Algorithm P) (v : Profile N O) (A : Set (N → O)) (n : N) :
    (O → ℝ) → O :=
  fun w => x.toFun (update v n w) A n

lemma Algorithm.choice_update (x : Algorithm P) (v : Profile N O) (A : Set (N → O)) (n : N)
    (w : O → ℝ) : x.choice (update v n w) A n = x.choice v A n := by
  funext w'; simp [Algorithm.choice]

/-- The base point of the potential: a fixed element of `Vₙ`. -/
noncomputable def Problem.basePoint (P : Problem N O) (n : N) : O → ℝ :=
  fun o => (P.nonempty n o).some

lemma Problem.basePoint_mem (P : Problem N O) (n : N) :
    P.basePoint n ∈ SinglePlayer.Box (P.V n) := fun o => (P.nonempty n o).some_mem

lemma Problem.bddBelow (P : Problem N O) (n : N) (o : O) : BddBelow (P.V n o) :=
  ⟨0, fun _ h => P.nonneg n o h⟩

/-- Weak monotonicity of `x` gives weak monotonicity of each bidder's choice function on
`Vₙ`. -/
lemma WeaklyMonotone.wmon_choice {x : Algorithm P} (hW : WeaklyMonotone x) {v : Profile N O}
    (hv : v ∈ P.Dom) {A : Set (N → O)} (hA : A ∈ P.feasible) (n : N) [DecidableEq O] :
    SinglePlayer.WMon (P.V n) (x.choice v A n) := by
  intro u hu w hw
  have h := hW (update v n u) (P.update_mem_dom hv hu) A hA n w hw
  simp only [update_idem, update_self] at h
  simp only [Algorithm.choice]
  linarith

variable [Fintype O]

open Classical in
/-- A payment rule that makes every weakly monotone algorithm truthful: bidder `n` pays
`vₙ · xₙ(v, A) - Uₙ(vₙ)`, where `Uₙ` is the potential (indirect utility) of the choice function
`w ↦ xₙ(w, v₋ₙ, A)` (`InvestmentGuarantees.SinglePlayer.potential`). -/
noncomputable def truthfulPayment (x : Algorithm P) : PaymentRule N O := fun v A n =>
  v n (x.toFun v A n) - SinglePlayer.potential (P.V n) (x.choice v A n) (P.basePoint n) (v n)

/-- **Existence direction of Lemma 2.2.** Every weakly monotone algorithm is truthful with the
payment rule `truthfulPayment x`. -/
theorem truthful_truthfulPayment {x : Algorithm P} (hW : WeaklyMonotone x) :
    Truthful x (truthfulPayment x) := by
  classical
  intro v hv A hA n w hw
  have hsub := SinglePlayer.potential_subgrad (hW.wmon_choice hv hA n) (fun o => P.ordConnected n o)
    (P.bddBelow n) (P.basePoint_mem n) _ w hw (v n) (hv n) rfl
  simp only [truthfulPayment, Algorithm.choice_update, update_self]
  have e1 : x.toFun (update v n w) A n = x.choice v A n w := rfl
  have e2 : x.toFun v A n = x.choice v A n (v n) := by simp [Algorithm.choice]
  rw [e1, e2]
  linarith

/-- **Lemma 2.2.** An algorithm is weakly monotone iff some payment rule makes it truthful. -/
theorem weaklyMonotone_iff_exists_truthful {x : Algorithm P} :
    WeaklyMonotone x ↔ ∃ p : PaymentRule N O, Truthful x p :=
  ⟨fun h => ⟨_, truthful_truthfulPayment h⟩, fun ⟨_, h⟩ => h.weaklyMonotone⟩

/-- **Corollary 2.11**, with weak monotonicity as the only hypothesis on the algorithm. For
every weakly monotone algorithm `x` and every `β ∈ [0, 1]`, some payment rule makes `x`
truthful, and in every truthful mechanism `(x, p)` the following are equivalent:
1. `x` is a `β`-approximation for investment;
2. `x` is a `β`-approximation for certain investment;
3. `x` has `β`-bounded confirming externalities. -/
theorem corollary_2_11_of_weaklyMonotone {x : Algorithm P} (hW : WeaklyMonotone x) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∃ p : PaymentRule N O, Truthful x p) ∧ ∀ p : PaymentRule N O, Truthful x p →
      [InvApprox x p β, CertainInvApprox x p β, BoundedConfirmingExternalities x p β].TFAE :=
  ⟨weaklyMonotone_iff_exists_truthful.1 hW, fun _ hT => corollary_2_11 hW hT hβ0 hβ1⟩

end InvestmentGuarantees
