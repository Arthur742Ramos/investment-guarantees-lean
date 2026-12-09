/-
Copyright (c) 2026 Arthur Freitas Ramos. Released under the Apache 2.0 license.
-/
module

public import InvestmentGuarantees.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic

/-!
# Knapsack definitions (statement-bearing)

The definitions used in the statements about the knapsack problem of Sections 1.1 and 3: the
threshold payment rule, the knapsack problem, the satisficing algorithm of Section 1.1 and the
investment instance of Table I. They are collected in one module, with the same import list as
`InvestmentGuarantees.Basic`, so that `Challenge.lean` can restate them verbatim.

* `thresholdPayment`: the threshold payment `τₙ(v₋ₙ, A, x) · xₙ(v, A)` of Section 2.2. Since the
  infimum is taken over a set that contains `vₙ,ₒ` for the realized outcome `o`, the cap at
  `sup V n o` in the paper's definition of `τ` never binds for the charged outcome, so the
  payment is the infimum itself.
* `Knapsack.problem`: outcomes `Bool` (`true` = packed), `V n true = [0, ∞)`, `V n false = {0}`,
  feasible sets `{a | ∑_{n packed} q n ≤ Q}` for sizes `0 < q n ≤ Q` (every item fits on its own,
  as in Section 1.1 and footnote 15).
* `Knapsack.satisficing T`: "pack only the most valuable item when its value is at least 99% of
  the sum of all values, and otherwise optimize exactly", with tie-breaking rule `T`.
* `Knapsack.TableI.ω ε`: the investment instance of Table I.
-/

open Finset Function

@[expose] public noncomputable section

namespace InvestmentGuarantees

set_option linter.unusedSectionVars false

variable {N O : Type} [Fintype N] [DecidableEq N] {P : Problem N O}

/-- The threshold payment rule `pₙ(v, A) = τₙ(v₋ₙ, A, x) · xₙ(v, A)`: the infimum of the values
`wₒ`, `w ∈ Vₙ`, for which `n` receives its current outcome `o = xₙ(v, A)`. -/
noncomputable def thresholdPayment (x : Algorithm P) : PaymentRule N O := fun v A n =>
  sInf {r | ∃ w ∈ P.Values n, x.toFun (update v n w) A n = x.toFun v A n ∧
    r = w (x.toFun v A n)}

namespace Knapsack

/-- The feasible packings for item sizes `q` and capacity `Q`. -/
def feasibleSet (q : N → ℝ) (Q : ℝ) : Set (N → Bool) :=
  {a | ∑ n ∈ univ.filter (fun n => a n = true), q n ≤ Q}

/-- The knapsack problem with bidders `N`: values `V n true = [0, ∞)`, `V n false = {0}`, and
feasible sets given by positive item sizes `q n ≤ Q` and a capacity `Q ≥ 0`. -/
def problem (N : Type) [Fintype N] [DecidableEq N] : Problem N Bool where
  V _ o := cond o (Set.Ici 0) {0}
  isClosed _ o := Bool.rec isClosed_singleton isClosed_Ici o
  ordConnected _ o := Bool.rec Set.ordConnected_singleton Set.ordConnected_Ici o
  nonempty _ o := Bool.rec (Set.singleton_nonempty 0) Set.nonempty_Ici o
  nonneg _ o := Bool.rec (Set.singleton_subset_iff.2 (Set.mem_Ici.2 le_rfl)) subset_rfl o
  feasible := {A | ∃ (q : N → ℝ) (Q : ℝ), 0 ≤ Q ∧ (∀ n, 0 < q n ∧ q n ≤ Q) ∧
    A = feasibleSet q Q}

/-- The value vector with value `t` for being packed and `0` for not being packed. -/
def vec (t : ℝ) : Bool → ℝ := fun o => cond o t 0

@[simp] lemma vec_true (t : ℝ) : vec t true = t := rfl
@[simp] lemma vec_false (t : ℝ) : vec t false = 0 := rfl

lemma vec_mem {n : N} {t : ℝ} (ht : 0 ≤ t) : vec t ∈ (problem N).Values n :=
  fun o => Bool.rec (Set.mem_singleton 0) (Set.mem_Ici.2 ht) o

lemma singleton_mem {q : N → ℝ} {Q : ℝ} (hq : ∀ n, 0 < q n ∧ q n ≤ Q) (m : N) :
    (fun n => decide (n = m)) ∈ feasibleSet q Q := by
  show ∑ n ∈ univ.filter (fun n => decide (n = m) = true), q n ≤ Q
  rw [Finset.filter_congr (fun n _ => decide_eq_true_iff), Finset.filter_eq',
    ite_eq_left (Finset.mem_univ m), Finset.sum_singleton]
  exact (hq m).2

lemma empty_mem {q : N → ℝ} {Q : ℝ} (hQ : 0 ≤ Q) : (fun _ => false) ∈ feasibleSet q Q := by
  show ∑ n ∈ univ.filter (fun _ => false = true), q n ≤ Q
  rw [Finset.filter_false_of_mem (fun _ _ => Bool.false_ne_true), Finset.sum_empty]
  exact hQ

end Knapsack

namespace Knapsack

variable {N : Type} [Fintype N] [DecidableEq N]

/-- The packing of the single item `m`. -/
def single (m : N) : N → Bool := fun n => decide (n = m)

/-- A tie-breaking rule for the satisficing algorithm: a choice `top w` of a most valuable item
for every vector of values `w`, and a choice `opt v A` of a welfare-maximizing packing in every
nonempty feasible set. -/
structure TieBreaking (N : Type) [Fintype N] [DecidableEq N] where
  /-- A most valuable item. -/
  top : (N → ℝ) → N
  le_top : ∀ (w : N → ℝ) (n : N), w n ≤ w (top w)
  /-- An exactly optimal packing. -/
  opt : Profile N Bool → Set (N → Bool) → N → Bool
  opt_mem : ∀ (v : Profile N Bool) (A : Set (N → Bool)), A.Nonempty → opt v A ∈ A
  le_opt : ∀ (v : Profile N Bool) (A : Set (N → Bool)), A.Nonempty → ∀ a ∈ A,
    welfare v a ≤ welfare v (opt v A)

/-- Total packing value `∑ₙ vₙ(packed)`. -/
def total (v : Profile N Bool) : ℝ := ∑ n, v n true

/-- The packing values `n ↦ vₙ(packed)`. -/
def packVals (v : Profile N Bool) : N → ℝ := fun n => v n true

/-- The 99% condition: the most valuable item has at least 99% of the total value. -/
def Satisfices (T : TieBreaking N) (v : Profile N Bool) : Prop :=
  (99 / 100 : ℝ) * total v ≤ v (T.top (packVals v)) true

open Classical in
/-- The satisficing rule of Section 1.1 (with tie-breaking rule `T`). -/
noncomputable def satisficingRule (T : TieBreaking N) (v : Profile N Bool) (A : Set (N → Bool)) :
    N → Bool :=
  if Satisfices T v then single (T.top (packVals v)) else T.opt v A

/-- The satisficing algorithm for the knapsack problem. -/
noncomputable def satisficing (T : TieBreaking N) : Algorithm (problem N) where
  toFun := satisficingRule T
  mem := by
    rintro v - A ⟨q, Q, hQ, hq, rfl⟩
    by_cases h : Satisfices T v
    · have e : satisficingRule T v (feasibleSet q Q) = single (T.top (packVals v)) := ite_eq_left h
      rw [e]
      exact singleton_mem hq _
    · have e : satisficingRule T v (feasibleSet q Q) = T.opt v (feasibleSet q Q) := ite_eq_right h
      rw [e]
      exact T.opt_mem v _ ⟨_, empty_mem hQ⟩

namespace TableI

/-- Item sizes of Table I. -/
def q : Fin 3 → ℝ := ![2 / 5, 3 / 5, 1 / 2]

/-- The feasible packings of Table I (capacity `1`). -/
def A : Set (Fin 3 → Bool) := feasibleSet q 1

lemma q_pos_le (n : Fin 3) : 0 < q n ∧ q n ≤ 1 := by
  fin_cases n
  · exact ⟨by norm_num [q], by norm_num [q]⟩
  · exact ⟨by norm_num [q], by norm_num [q]⟩
  · exact ⟨by norm_num [q], by norm_num [q]⟩

lemma A_mem : A ∈ (problem (Fin 3)).feasible := ⟨q, 1, zero_le_one, q_pos_le, rfl⟩

/-- The value profile with packing values `t`. -/
def prof (t : Fin 3 → ℝ) : Profile (Fin 3) Bool := fun n => vec (t n)

/-- Values `(s, 1, 0.5)`. -/
def vals (s : ℝ) : Fin 3 → ℝ := ![s, 1, 1 / 2]

lemma vals_nonneg {s : ℝ} (hs : 0 ≤ s) : ∀ n, 0 ≤ vals s n := by
  intro n
  fin_cases n
  · exact hs
  · exact zero_le_one
  · exact (one_half_pos (α := ℝ)).le

lemma cond_nonneg {ε : ℝ} (hε : 0 ≤ ε) (j : Bool) : 0 ≤ cond j (200 + 2 * ε) ε :=
  Bool.rec hε (add_nonneg (Nat.ofNat_nonneg 200) (mul_nonneg zero_le_two hε)) j

/-- The investment instance of Table I. Investment `false` keeps value `ε` at cost `0`;
investment `true` raises `A`'s value to `200 + 2ε` at cost `200`. -/
def ω (ε : ℝ) (hε : 0 ≤ ε) : InvestmentInstance (problem (Fin 3)) Unit Bool where
  prob _ := 1
  prob_nonneg _ := zero_le_one
  prob_sum := Fintype.sum_unique _
  investor := 0
  value j _ := vec (cond j (200 + 2 * ε) ε)
  cost j := cond j 200 0
  statusQuo := ⟨false, rfl⟩
  others _ := prof (vals 0)
  feas _ := A
  value_mem j _ := vec_mem (cond_nonneg hε j)
  others_mem _ m _ := vec_mem (vals_nonneg le_rfl m)
  feas_mem _ := A_mem

end TableI

end Knapsack

end InvestmentGuarantees
