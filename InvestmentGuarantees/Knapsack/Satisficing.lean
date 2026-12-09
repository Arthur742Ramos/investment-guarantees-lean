/-
Copyright (c) 2026 Arthur Freitas Ramos. Released under the Apache 2.0 license.
-/
module

public import InvestmentGuarantees.Knapsack.Basic
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.Preorder.Finite

/-!
# The satisficing algorithm of Section 1.1

"A satisficing algorithm that packs only the most valuable item when its value is at least 99%
of the sum of all values, and otherwise optimizes exactly."

The source does not say how ties are broken (between equally valuable items, which only matters
when all values are `0`, and between optimal packings). We therefore formalize a family of
algorithms, one for each `TieBreaking` rule: `top` picks a most valuable item and `opt` picks a
welfare-maximizing feasible packing. Every result in this file holds for every tie-breaking rule.

* `satisficing_weaklyMonotone`: the algorithm is (weakly) monotone.
* `satisficing_truthful`: its threshold mechanism is truthful.
* `satisficing_allocApprox`: it is a `99/100`-approximation for allocation on the knapsack
  problem (every item fits on its own), uniformly in the number of bidders.
-/

open Finset Function

@[expose] public section

namespace InvestmentGuarantees.Knapsack

set_option linter.unusedSectionVars false

variable {N : Type} [Fintype N] [DecidableEq N]

/-- Tie-breaking rules exist (whenever there is at least one bidder). -/
theorem TieBreaking.nonempty [Nonempty N] : Nonempty (TieBreaking N) := by
  classical
  refine ⟨{ top := fun w => (Finite.exists_max w).choose
            le_top := fun w => (Finite.exists_max w).choose_spec
            opt := fun v A => if h : A.Nonempty then
              (Set.toFinite A).exists_maximalFor (welfare v) A h |>.choose else fun _ => false
            opt_mem := ?_
            le_opt := ?_ }⟩
  · intro v A hA
    simp only [hA, ↓reduceDIte]
    exact ((Set.toFinite A).exists_maximalFor (welfare v) A hA).choose_spec.prop
  · intro v A hA a ha
    simp only [hA, ↓reduceDIte]
    have hm := ((Set.toFinite A).exists_maximalFor (welfare v) A hA).choose_spec
    rcases le_total (welfare v a) (welfare v ((Set.toFinite A).exists_maximalFor (welfare v) A
      hA).choose) with h | h
    · exact h
    · exact hm.2 ha h

variable (T : TieBreaking N)

lemma welfare_eq_sum_packed {v : Profile N Bool} (hv : v ∈ (problem N).Dom) (a : N → Bool) :
    welfare v a = ∑ n, if a n then v n true else 0 := by
  unfold welfare
  refine Finset.sum_congr rfl fun n _ => ?_
  cases h : a n <;> simp [(mem_values.1 (hv n)).2]

lemma welfare_le_total {v : Profile N Bool} (hv : v ∈ (problem N).Dom) (a : N → Bool) :
    welfare v a ≤ total v := by
  rw [welfare_eq_sum_packed hv]
  refine Finset.sum_le_sum fun n _ => ?_
  split_ifs
  · exact le_rfl
  · exact (mem_values.1 (hv n)).1

lemma welfare_nonneg {v : Profile N Bool} (hv : v ∈ (problem N).Dom) (a : N → Bool) :
    0 ≤ welfare v a := by
  rw [welfare_eq_sum_packed hv]
  exact Finset.sum_nonneg fun n _ => by split_ifs <;> simp [(mem_values.1 (hv n)).1]

lemma welfare_single {v : Profile N Bool} (hv : v ∈ (problem N).Dom) (m : N) :
    welfare v (single m) = v m true := by
  rw [welfare_eq_sum_packed hv]
  simp [single]

lemma le_total_sub {v : Profile N Bool} (hv : v ∈ (problem N).Dom) {m k : N} (hmk : k ≠ m) :
    v k true + v m true ≤ total v := by
  unfold total
  rw [← Finset.sum_pair (f := fun n => v n true) hmk]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by simp) fun n _ _ => (mem_values.1 (hv n)).1

/-- **Allocative guarantee 99%**: the satisficing algorithm is a `99/100`-approximation for
allocation on the knapsack problem. -/
theorem satisficing_allocApprox : AllocApprox (satisficing T) (99 / 100) := by
  intro v hv A hA
  have hAne : A.Nonempty := (satisficing T).feasible_nonempty hv hA
  unfold algWelfare
  change 99 / 100 * optWelfare v A ≤ welfare v (satisficingRule T v A)
  unfold satisficingRule
  split_ifs with hs
  · rw [welfare_single hv]
    have : optWelfare v A ≤ total v := optWelfare_le v hAne fun a _ => welfare_le_total hv a
    unfold Satisfices at hs
    linarith
  · have h1 : optWelfare v A ≤ welfare v (T.opt v A) :=
      optWelfare_le v hAne fun a ha => T.le_opt v A hAne a ha
    have h0 : 0 ≤ welfare v (T.opt v A) := welfare_nonneg hv _
    linarith

/-- **Monotonicity**: raising the value of a packed bidder keeps it packed. -/
theorem satisficing_packed_of_le {v : Profile N Bool} (hv : v ∈ (problem N).Dom)
    {A : Set (N → Bool)} (hA : A ∈ (problem N).feasible) {n : N} {t : ℝ} (ht : v n true ≤ t)
    (hp : (satisficing T).toFun v A n = true) :
    (satisficing T).toFun (update v n (vec t)) A n = true := by
  have hvn := eq_vec (hv n)
  set v' := update v n (vec t) with hv'def
  rcases ht.eq_or_lt with hd | hd
  · have : v' = v := by rw [hv'def, ← hd, ← hvn]; simp
    rw [this]; exact hp
  have hAne : A.Nonempty := (satisficing T).feasible_nonempty hv hA
  have hv'mem : v' ∈ (problem N).Dom :=
    (problem N).update_mem_dom hv (vec_mem ((mem_values.1 (hv n)).1.trans ht))
  have hv'n : v' n true = t := by simp [hv'def]
  have hv'k : ∀ k, k ≠ n → v' k = v k := fun k hk => by simp [hv'def, update_of_ne hk]
  have htot : total v' = total v + (t - v n true) := by
    unfold total
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ n), ← Finset.sum_erase_add _ _ (Finset.mem_univ n)]
    rw [Finset.sum_congr rfl fun k hk => by rw [hv'k k (Finset.ne_of_mem_erase hk)], hv'n]
    ring
  have hle : ∀ k, v' k true ≤ v' (T.top (packVals v')) true := fun k => T.le_top (packVals v') k
  change satisficingRule T v' A n = true
  change satisficingRule T v A n = true at hp
  unfold satisficingRule at hp ⊢
  by_cases hs : Satisfices T v
  · -- `n` was the satisficing item
    simp only [hs, ↓reduceIte] at hp
    have hnm : n = T.top (packVals v) := by simpa [single] using hp
    have hs' : Satisfices T v' := by
      unfold Satisfices at hs ⊢
      rw [← hnm] at hs
      have := hle n
      rw [hv'n] at this
      rw [htot]; nlinarith
    simp only [hs', ↓reduceIte]
    -- `n` is now the unique most valuable item
    simp only [single, decide_eq_true_eq]
    by_contra hne
    have hk := hle n
    rw [hv'n, hv'k _ (Ne.symm hne)] at hk
    have h1 := le_total_sub hv (Ne.symm hne)
    unfold Satisfices at hs
    rw [← hnm] at hs
    have h0 : 0 ≤ total v := by
      unfold total; exact Finset.sum_nonneg fun k _ => (mem_values.1 (hv k)).1
    linarith
  · simp only [hs, ↓reduceIte] at hp
    by_cases hs' : Satisfices T v'
    · simp only [hs', ↓reduceIte]
      simp only [single, decide_eq_true_eq]
      by_contra hne
      unfold Satisfices at hs hs'
      push Not at hs
      rw [hv'k _ (Ne.symm hne)] at hs'
      have := T.le_top (packVals v) (T.top (packVals v'))
      simp only [packVals] at this
      rw [htot] at hs'
      nlinarith
    · simp only [hs', ↓reduceIte]
      by_contra hun
      rw [Bool.not_eq_true] at hun
      have h1 := T.le_opt v' A hAne (T.opt v A) (T.opt_mem v A hAne)
      have h2 := T.le_opt v A hAne (T.opt v' A) (T.opt_mem v' A hAne)
      have e1 := welfare_update_sub v n (vec t) (v n) (T.opt v A)
      have e2 := welfare_update_sub v n (vec t) (v n) (T.opt v' A)
      simp only [update_eq_self] at e1 e2
      rw [hp] at e1; rw [hun] at e2
      simp only [vec_true, vec_false] at e1 e2
      rw [hvn] at e2; simp only [vec_false] at e2
      rw [← hv'def] at e1 e2
      linarith

/-- The satisficing algorithm is weakly monotone. -/
theorem satisficing_weaklyMonotone : WeaklyMonotone (satisficing T) :=
  weaklyMonotone_of_packed fun _ hv _ hA _ _ ht hp => satisficing_packed_of_le T hv hA ht hp

/-- The threshold mechanism built on the satisficing algorithm is truthful. -/
theorem satisficing_truthful : Truthful (satisficing T) (thresholdPayment (satisficing T)) :=
  truthful_thresholdPayment (satisficing_weaklyMonotone T)

end InvestmentGuarantees.Knapsack
