/-
Copyright (c) 2026 Arthur Freitas Ramos. Released under the Apache 2.0 license.
-/
module

public import InvestmentGuarantees.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Truthful mechanisms: basic facts

* `Truthful.weaklyMonotone`: the easy direction of Lemma 2.2 (a truthful mechanism has a
  weakly monotone algorithm).
* `Truthful.payment_eq_of_outcome_eq`: the taxation principle (two reports of bidder `n` that
  give `n` the same outcome give `n` the same payment).
* `externality_eq_of_confirms`: Proposition 2.7.
* `algWelfare_update_sub`: the accounting identity used in Theorems 2.9 and 2.10.
-/

open Finset Function

@[expose] public section

namespace InvestmentGuarantees

set_option linter.unusedSectionVars false

variable {N O : Type} [Fintype N] [DecidableEq N] {P : Problem N O}

lemma Problem.update_mem_dom {v : Profile N O} (hv : v ∈ P.Dom) {n : N} {w : O → ℝ}
    (hw : w ∈ P.Values n) : update v n w ∈ P.Dom := by
  intro m
  by_cases h : m = n
  · subst h; simpa using hw
  · simpa [update_of_ne h] using hv m

lemma welfare_update (v : Profile N O) (n : N) (w : O → ℝ) (a : N → O) :
    welfare (update v n w) a = ∑ m ∈ univ.erase n, v m (a m) + w (a n) := by
  unfold welfare
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ n)]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [update_of_ne (Finset.ne_of_mem_erase hm)]
  · simp

lemma welfare_eq_erase_add (v : Profile N O) (n : N) (a : N → O) :
    welfare v a = ∑ m ∈ univ.erase n, v m (a m) + v n (a n) := by
  simpa using welfare_update v n (v n) a

lemma welfare_update_sub (v : Profile N O) (n : N) (w w' : O → ℝ) (a : N → O) :
    welfare (update v n w) a - welfare (update v n w') a = w (a n) - w' (a n) := by
  rw [welfare_update, welfare_update]; ring

/-- The easy direction of Lemma 2.2: if `(x, p)` is truthful then `x` is weakly monotone. -/
theorem Truthful.weaklyMonotone {x : Algorithm P} {p : PaymentRule N O} (h : Truthful x p) :
    WeaklyMonotone x := by
  intro v hv A hA n w hw
  have h1 := h v hv A hA n w hw
  have h2 := h (update v n w) (P.update_mem_dom hv hw) A hA n (v n) (hv n)
  simp only [update_idem, update_eq_self, update_self] at h2
  linarith

/-- The taxation principle: if two reports of bidder `n` (against the same `v₋ₙ` and `A`) give
`n` the same outcome, they give `n` the same payment. -/
theorem Truthful.payment_eq_of_outcome_eq {x : Algorithm P} {p : PaymentRule N O}
    (h : Truthful x p) {v : Profile N O} (hv : v ∈ P.Dom) {A : Set (N → O)}
    (hA : A ∈ P.feasible) {n : N} {w w' : O → ℝ} (hw : w ∈ P.Values n) (hw' : w' ∈ P.Values n)
    (he : x.toFun (update v n w) A n = x.toFun (update v n w') A n) :
    p (update v n w) A n = p (update v n w') A n := by
  have h1 := h (update v n w) (P.update_mem_dom hv hw) A hA n w' hw'
  have h2 := h (update v n w') (P.update_mem_dom hv hw') A hA n w hw
  simp only [update_idem, update_self] at h1 h2
  rw [he] at h1 h2
  linarith

/-- Accounting identity: welfare after the change from `vₙ` to `w`, minus the change in `n`'s
utility, equals the welfare before plus the externality. -/
theorem algWelfare_update_sub (x : Algorithm P) (p : PaymentRule N O) (v : Profile N O)
    (A : Set (N → O)) (n : N) (w : O → ℝ) :
    algWelfare x (update v n w) A
        - ((w (x.toFun (update v n w) A n) - p (update v n w) A n)
          - (v n (x.toFun v A n) - p v A n))
      = algWelfare x v A + externality x p n w v A := by
  unfold algWelfare externality
  rw [welfare_update, welfare_eq_erase_add v n, Finset.sum_sub_distrib]
  ring

/-- Proposition 2.7: for a weakly monotone `x` in a truthful mechanism `(x, p)`, the
externality of a change from `vₙ` to `ṽₙ` that confirms `xₙ(v, A)` is
`∑ₘ vₘ · [xₘ(ṽₙ, v₋ₙ, A) - xₘ(v, A)]`, which does not depend on `p`. -/
theorem externality_eq_of_confirms {x : Algorithm P} {p : PaymentRule N O}
    (hW : WeaklyMonotone x) (hT : Truthful x p) {v : Profile N O} (hv : v ∈ P.Dom)
    {A : Set (N → O)} (hA : A ∈ P.feasible) {n : N} {w : O → ℝ} (hw : w ∈ P.Values n)
    (hc : Confirms (v n) w (x.toFun v A n)) :
    externality x p n w v A = welfare v (x.toFun (update v n w) A) - welfare v (x.toFun v A) := by
  -- (4): `[ṽₙ - vₙ] · [xₙ(ṽ) - xₙ(v)] = 0`.
  have h4a := hW v hv A hA n w hw
  have h4b := hc (x.toFun (update v n w) A n)
  -- (5): the two incentive constraints.
  have h5a := hT v hv A hA n w hw
  have h5b := hT (update v n w) (P.update_mem_dom hv hw) A hA n (v n) (hv n)
  simp only [update_idem, update_eq_self, update_self] at h5b
  unfold externality
  rw [welfare_eq_erase_add v n (x.toFun (update v n w) A), welfare_eq_erase_add v n (x.toFun v A),
    Finset.sum_sub_distrib]
  linarith

end InvestmentGuarantees
