/-
Copyright (c) 2026 Arthur Freitas Ramos. Released under the Apache 2.0 license.
-/
module

public import InvestmentGuarantees.Main
public import InvestmentGuarantees.Knapsack.Defs

/-!
# The knapsack problem and threshold prices

The knapsack problem of Sections 1.1 and 3 as an allocation problem in the sense of
Section 2.1: outcomes `Bool` (`true` = packed), `V n true = [0, ∞)`, `V n false = {0}`, and the
feasible sets are `{a | ∑_{n packed} q n ≤ Q}` for item sizes `0 < q n ≤ Q` (every item fits on
its own, as in Section 1.1 and footnote 15).

* `thresholdPayment`: the threshold payment `τₙ(v₋ₙ, A, x) · xₙ(v, A)` of Section 2.2. Since
  the infimum is taken over a set that contains `vₙ,ₒ` for the realized outcome `o`, the cap at
  `sup V n o` in the paper's definition of `τ` never binds for the charged outcome, so the
  payment is the infimum itself.
* `truthful_thresholdPayment`: for the knapsack problem every weakly monotone algorithm is
  truthful with threshold payments (Lemma 2.2 in the packing case; the "monotone algorithm plus
  threshold rule" construction of Section 1.1).
* `corollary_2_11_knapsack`: Corollary 2.11 for weakly monotone knapsack algorithms, with no
  payment rule in the hypotheses.
-/

open Finset Function

@[expose] public section

namespace InvestmentGuarantees

set_option linter.unusedSectionVars false

variable {N O : Type} [Fintype N] [DecidableEq N] {P : Problem N O}

namespace Knapsack

lemma mem_values {n : N} {w : Bool → ℝ} :
    w ∈ (problem N).Values n ↔ 0 ≤ w true ∧ w false = 0 := by
  constructor
  · intro h
    exact ⟨by simpa [problem] using h true, by simpa [problem] using h false⟩
  · rintro ⟨h1, h2⟩ o
    cases o <;> simp [problem, h1, h2]

lemma eq_vec {n : N} {w : Bool → ℝ} (hw : w ∈ (problem N).Values n) : w = vec (w true) := by
  funext o; cases o
  · simp [(mem_values.1 hw).2]
  · simp

variable {x : Algorithm (problem N)}

/-- Weak monotonicity in the knapsack problem: raising the packing value of a packed bidder keeps
it packed (Section 2.2). -/
theorem packed_of_le (hW : WeaklyMonotone x) {v : Profile N Bool} (hv : v ∈ (problem N).Dom)
    {A : Set (N → Bool)} (hA : A ∈ (problem N).feasible) {n : N} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (hp : x.toFun (update v n (vec s)) A n = true) :
    x.toFun (update v n (vec t)) A n = true := by
  have h := hW (update v n (vec s)) ((problem N).update_mem_dom hv (vec_mem hs)) A hA n (vec t)
    (vec_mem (hs.trans hst))
  simp only [update_idem, update_self, hp] at h
  by_contra hne
  rw [Bool.not_eq_true] at hne
  rw [hne] at h
  simp at h
  have hts : t = s := le_antisymm h hst
  rw [hts] at hne
  rw [hp] at hne
  exact Bool.noConfusion hne

/-- Conversely, the packing monotonicity property gives weak monotonicity. -/
theorem weaklyMonotone_of_packed (h : ∀ v ∈ (problem N).Dom, ∀ A ∈ (problem N).feasible, ∀ n t,
      v n true ≤ t → x.toFun v A n = true → x.toFun (update v n (vec t)) A n = true) :
    WeaklyMonotone x := by
  intro v hv A hA n w hw
  have hvn := eq_vec (hv n)
  have hwn := eq_vec hw
  rw [hwn]
  conv => rhs; rw [hvn]
  set t := v n true
  set t' := w true
  have hv' : update v n (vec t) = v := by rw [← hvn]; simp
  rcases hb : x.toFun (update v n (vec t')) A n with _ | _ <;>
    rcases hb' : x.toFun v A n with _ | _ <;> simp
  · -- unpacked at `t'`, packed at `t`: `t' ≤ t`
    by_contra hlt
    push Not at hlt
    have := h v hv A hA n t' hlt.le hb'
    rw [hb] at this; exact Bool.noConfusion this
  · -- packed at `t'`, unpacked at `t`: `t ≤ t'`
    by_contra hlt
    push Not at hlt
    have hmem : update v n (vec t') ∈ (problem N).Dom :=
      (problem N).update_mem_dom hv (vec_mem (mem_values.1 hw).1)
    have := h _ hmem A hA n t (by simp; exact hlt.le) hb
    rw [update_idem, hv', hb'] at this; exact Bool.noConfusion this

/-- The set of packing values of `n` at which `n` is packed (against `v₋ₙ` and `A`). -/
def packSet (x : Algorithm (problem N)) (v : Profile N Bool) (A : Set (N → Bool)) (n : N) :
    Set ℝ :=
  {r | ∃ w ∈ (problem N).Values n, x.toFun (update v n w) A n = true ∧ r = w true}

lemma packSet_update (v : Profile N Bool) (A : Set (N → Bool)) (n : N) (w : Bool → ℝ) :
    packSet x (update v n w) A n = packSet x v A n := by
  simp [packSet, update_idem]

lemma thresholdPayment_of_packed {v : Profile N Bool} {A : Set (N → Bool)} {n : N}
    (h : x.toFun v A n = true) : thresholdPayment x v A n = sInf (packSet x v A n) := by
  simp [thresholdPayment, packSet, h]

lemma thresholdPayment_of_unpacked {v : Profile N Bool} (hv : v ∈ (problem N).Dom)
    {A : Set (N → Bool)} {n : N} (h : x.toFun v A n = false) : thresholdPayment x v A n = 0 := by
  have : {r | ∃ w ∈ (problem N).Values n, x.toFun (update v n w) A n = x.toFun v A n ∧
      r = w (x.toFun v A n)} = {0} := by
    ext r
    simp only [h, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, -, rfl⟩; exact (mem_values.1 hw).2
    · rintro rfl
      exact ⟨v n, hv n, by simp [h], ((mem_values.1 (hv n)).2).symm⟩
  simp [thresholdPayment, this]

lemma packSet_bddBelow (v : Profile N Bool) (A : Set (N → Bool)) (n : N) :
    BddBelow (packSet x v A n) := ⟨0, by rintro _ ⟨w, hw, -, rfl⟩; exact (mem_values.1 hw).1⟩

/-- **The threshold mechanism is truthful** for every weakly monotone knapsack algorithm. -/
theorem truthful_thresholdPayment (hW : WeaklyMonotone x) : Truthful x (thresholdPayment x) := by
  intro v hv A hA n w hw
  have hvn := eq_vec (hv n)
  set t := v n true with ht
  have ht0 : 0 ≤ t := (mem_values.1 (hv n)).1
  have hv' : update v n (vec t) = v := by rw [← hvn]; simp
  have hwmem := (problem N).update_mem_dom hv hw
  have hS := packSet_update (x := x) v A n w
  -- `t` is a lower bound of the packing set when `n` is unpacked at `v`
  have hlow : x.toFun v A n = false → ∀ r ∈ packSet x v A n, t ≤ r := by
    rintro hun r ⟨w', hw', hp, rfl⟩
    by_contra hlt
    push Not at hlt
    have hp' : x.toFun (update v n (vec (w' true))) A n = true := by rwa [← eq_vec hw']
    have := packed_of_le hW hv hA (mem_values.1 hw').1 hlt.le hp'
    rw [hv', hun] at this; exact Bool.noConfusion this
  rcases hb' : x.toFun (update v n w) A n with _ | _ <;>
    rcases hb : x.toFun v A n with _ | _
  · rw [thresholdPayment_of_unpacked hwmem hb', thresholdPayment_of_unpacked hv hb]
  · rw [thresholdPayment_of_unpacked hwmem hb', thresholdPayment_of_packed hb]
    have : sInf (packSet x v A n) ≤ t := csInf_le (packSet_bddBelow v A n)
      ⟨v n, hv n, by simpa using hb, rfl⟩
    rw [hvn]; simp only [vec_true, vec_false]; linarith
  · rw [thresholdPayment_of_packed hb', thresholdPayment_of_unpacked hv hb, hS]
    have hne : (packSet x v A n).Nonempty := ⟨w true, w, hw, hb', rfl⟩
    have : t ≤ sInf (packSet x v A n) := le_csInf hne (hlow hb)
    rw [hvn]; simp only [vec_true, vec_false]; linarith
  · rw [thresholdPayment_of_packed hb', thresholdPayment_of_packed hb, hS]

/-- Lemma 2.2 for the knapsack problem: a knapsack algorithm is weakly monotone iff some payment
rule makes it truthful. -/
theorem weaklyMonotone_iff_exists_truthful :
    WeaklyMonotone x ↔ ∃ p : PaymentRule N Bool, Truthful x p :=
  ⟨fun h => ⟨_, truthful_thresholdPayment h⟩, fun ⟨_, h⟩ => h.weaklyMonotone⟩

/-- **Corollary 2.11 for the knapsack problem**, with weak monotonicity as the only hypothesis
on the algorithm: the three statements are equivalent in the threshold mechanism, and the
investment guarantee is the same in every truthful mechanism that uses `x`. -/
theorem corollary_2_11_knapsack (hW : WeaklyMonotone x) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    [InvApprox x (thresholdPayment x) β, CertainInvApprox x (thresholdPayment x) β,
      BoundedConfirmingExternalities x (thresholdPayment x) β].TFAE :=
  corollary_2_11 hW (truthful_thresholdPayment hW) hβ0 hβ1

end Knapsack

end InvestmentGuarantees
