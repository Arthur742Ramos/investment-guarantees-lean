/-
Copyright (c) 2026 Arthur Freitas Ramos. Released under the Apache 2.0 license.
-/
module

public import InvestmentGuarantees.Mechanism
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The pivotal bound and the investment guarantees

This file contains the proofs of Theorems 2.6, 2.9 and 2.10 of the paper. They all go through
one condition, `PivotalBound`, which plays the role of the paper's `β`-pivotality
(Definition A.6, Lemma A.7) but is stated without threshold prices:

for every instance `(v, A)`, bidder `n` and `w, w' ∈ Vₙ`,
`β (W*(w', v₋ₙ, A) - uₙ(w')) ≤ W_x(w, v₋ₙ, A) - uₙ(w)`,

where `uₙ(w) = Uₙ(w) - Uₙ(ℓₙ)` is bidder `n`'s utility in the truthful mechanism, normalized by
its utility at the lowest point `ℓₙ = (min V n o)ₒ` of `Vₙ`. The lowest point is a type of zero
normalized utility, which is all the paper's threshold type `τₙ` is used for in the proof of
Lemma A.7 and Theorem 2.6. The threshold type is constructed only inside the proof of
`pivotalBound_of_bounded` (Theorem 2.10), from the price menu of the truthful mechanism; this
avoids the infinite-threshold case that the paper sets aside in its footnote 6.
-/

open Finset Function

@[expose] public section

namespace InvestmentGuarantees

set_option linter.unusedSectionVars false

variable {N O : Type} [Fintype N] [DecidableEq N] {P : Problem N O}

namespace Problem

variable (P)

/-- The lowest point `ℓₙ = (min V n o)ₒ` of `Vₙ`. -/
noncomputable def lower (n : N) : O → ℝ := fun o => sInf (P.V n o)

lemma bddBelow_V (n : N) (o : O) : BddBelow (P.V n o) := ⟨0, fun _ hy => P.nonneg n o hy⟩

lemma lower_mem (n : N) : P.lower n ∈ P.Values n := fun o =>
  (P.isClosed n o).csInf_mem (P.nonempty n o) (P.bddBelow_V n o)

lemma lower_le {n : N} {w : O → ℝ} (hw : w ∈ P.Values n) (o : O) : P.lower n o ≤ w o :=
  csInf_le (P.bddBelow_V n o) (hw o)

lemma mem_of_between {n : N} {o : O} {a b c : ℝ} (ha : a ∈ P.V n o) (hb : b ∈ P.V n o)
    (h1 : min a b ≤ c) (h2 : c ≤ max a b) : c ∈ P.V n o := by
  rcases le_total a b with h | h
  · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2
    exact (P.ordConnected n o).out ha hb ⟨h1, h2⟩
  · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2
    exact (P.ordConnected n o).out hb ha ⟨h1, h2⟩

end Problem

lemma finite_welfare_image (v : Profile N O) (A : Set (N → O)) [Fintype O] :
    (welfare v '' A).Finite := Set.toFinite _

lemma welfare_le_optWelfare [Fintype O] (v : Profile N O) {A : Set (N → O)} {a : N → O}
    (ha : a ∈ A) : welfare v a ≤ optWelfare v A :=
  le_csSup (finite_welfare_image v A).bddAbove ⟨a, ha, rfl⟩

lemma exists_optWelfare_eq [Fintype O] (v : Profile N O) {A : Set (N → O)} (hA : A.Nonempty) :
    ∃ a ∈ A, welfare v a = optWelfare v A :=
  (hA.image _).csSup_mem (finite_welfare_image v A)

lemma optWelfare_le [Fintype O] (v : Profile N O) {A : Set (N → O)} (hA : A.Nonempty) {c : ℝ}
    (h : ∀ a ∈ A, welfare v a ≤ c) : optWelfare v A ≤ c :=
  csSup_le (hA.image _) (by rintro _ ⟨a, ha, rfl⟩; exact h a ha)

lemma Algorithm.feasible_nonempty (x : Algorithm P) {v : Profile N O} (hv : v ∈ P.Dom)
    {A : Set (N → O)} (hA : A ∈ P.feasible) : A.Nonempty := ⟨_, x.mem v hv A hA⟩

/-- Bidder `n`'s utility `w · xₙ(w, v₋ₙ, A) - pₙ(w, v₋ₙ, A)` from report (and value) `w`. -/
def util (x : Algorithm P) (p : PaymentRule N O) (v : Profile N O) (A : Set (N → O)) (n : N)
    (w : O → ℝ) : ℝ :=
  w (x.toFun (update v n w) A n) - p (update v n w) A n

/-- Utility normalized to be zero at the lowest point `ℓₙ` of `Vₙ`. -/
noncomputable def nutil (x : Algorithm P) (p : PaymentRule N O) (v : Profile N O)
    (A : Set (N → O)) (n : N) (w : O → ℝ) : ℝ :=
  util x p v A n w - util x p v A n (P.lower n)

lemma util_update (x : Algorithm P) (p : PaymentRule N O) (v : Profile N O) (A : Set (N → O))
    (n : N) (z w : O → ℝ) : util x p (update v n z) A n w = util x p v A n w := by
  simp [util, update_idem]

lemma nutil_update (x : Algorithm P) (p : PaymentRule N O) (v : Profile N O) (A : Set (N → O))
    (n : N) (z w : O → ℝ) : nutil x p (update v n z) A n w = nutil x p v A n w := by
  simp [nutil, util_update]

variable {x : Algorithm P} {p : PaymentRule N O}

/-- Incentive compatibility in terms of `util`. -/
lemma Truthful.le_util (hT : Truthful x p) {v : Profile N O} (hv : v ∈ P.Dom)
    {A : Set (N → O)} (hA : A ∈ P.feasible) {n : N} {w z : O → ℝ} (hw : w ∈ P.Values n)
    (hz : z ∈ P.Values n) :
    w (x.toFun (update v n z) A n) - p (update v n z) A n ≤ util x p v A n w := by
  have h := hT (update v n w) (P.update_mem_dom hv hw) A hA n z hz
  simpa [update_idem, util] using h

lemma Truthful.nutil_nonneg (hT : Truthful x p) {v : Profile N O} (hv : v ∈ P.Dom)
    {A : Set (N → O)} (hA : A ∈ P.feasible) {n : N} {w : O → ℝ} (hw : w ∈ P.Values n) :
    0 ≤ nutil x p v A n w := by
  have h := hT.le_util hv hA hw (P.lower_mem n)
  have h2 := P.lower_le hw (x.toFun (update v n (P.lower n)) A n)
  unfold nutil util at *
  linarith

/-- The threshold-free form of `β`-pivotality (Definition A.6). -/
def PivotalBound (x : Algorithm P) (p : PaymentRule N O) (β : ℝ) : Prop :=
  ∀ v ∈ P.Dom, ∀ A ∈ P.feasible, ∀ n, ∀ w ∈ P.Values n, ∀ w' ∈ P.Values n,
    β * (optWelfare (update v n w') A - nutil x p v A n w')
      ≤ algWelfare x (update v n w) A - nutil x p v A n w

/-! ### Lemma A.7, first half: certain investment gives the pivotal bound -/

theorem pivotalBound_of_certain [Fintype O] {β : ℝ} (hβ : 0 ≤ β) (h : CertainInvApprox x p β) :
    PivotalBound x p β := by
  intro v hv A hA n w hw w' hw'
  let val : Fin 3 → O → ℝ := ![w, w', P.lower n]
  have hval : ∀ j, val j ∈ P.Values n := by
    intro j; fin_cases j
    · exact hw
    · exact hw'
    · exact P.lower_mem n
  let ω : InvestmentInstance P Unit (Fin 3) :=
    { prob := fun _ => 1
      prob_nonneg := fun _ => zero_le_one
      prob_sum := by simp
      investor := n
      value := fun j _ => val j
      cost := ![nutil x p v A n w, nutil x p v A n w', 0]
      statusQuo := ⟨2, rfl⟩
      others := fun _ => v
      feas := fun _ => A
      value_mem := fun j _ => hval j
      others_mem := fun _ m _ => hv m
      feas_mem := fun _ => hA }
  have key := h Unit (Fin 3) rfl ω
  have hpay : ∀ j, ω.payoff x p j = util x p v A n (P.lower n) := by
    intro j
    fin_cases j <;>
      simp [ω, val, InvestmentInstance.payoff, InvestmentInstance.profile, nutil, util]
  have hBR : (2 : Fin 3) ∈ ω.bestResponses x p := fun j' => by rw [hpay, hpay]
  have hBR0 : (0 : Fin 3) ∈ ω.bestResponses x p := fun j' => by rw [hpay, hpay]
  have h1 : investmentWelfare x p ω ≤ algWelfare x (update v n w) A - nutil x p v A n w := by
    refine csInf_le (Set.toFinite _).bddBelow ⟨0, hBR0, ?_⟩
    simp [ω, val, InvestmentInstance.algNetWelfare, InvestmentInstance.profile]
  have h2 : optWelfare (update v n w') A - nutil x p v A n w' ≤ optInvestmentWelfare ω := by
    refine le_csSup (Set.toFinite _).bddAbove ⟨1, ?_⟩
    simp [ω, val, InvestmentInstance.optNetWelfare, InvestmentInstance.profile]
  have _ := hBR
  calc β * (optWelfare (update v n w') A - nutil x p v A n w')
      ≤ β * optInvestmentWelfare ω := mul_le_mul_of_nonneg_left h2 hβ
    _ ≤ investmentWelfare x p ω := key
    _ ≤ _ := h1

/-! ### Lemma A.7, second half, and Theorem 2.6: the pivotal bound gives the guarantee for
investment under uncertainty -/

theorem invApprox_of_pivotalBound [Fintype O] (hT : Truthful x p) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (h : PivotalBound x p β) : InvApprox x p β := by
  intro S J _ _ ω
  obtain ⟨j0, hj0⟩ := ω.statusQuo
  -- the base profile in state `s` (others' values, status-quo value for the investor)
  obtain ⟨base, hbase⟩ : ∃ base : S → Profile N O, ∀ s, base s = ω.profile j0 s :=
    ⟨_, fun _ => rfl⟩
  have hbase_mem : ∀ s, base s ∈ P.Dom := by
    intro s m
    rw [hbase]
    by_cases hm : m = ω.investor
    · subst hm; simpa [InvestmentInstance.profile] using ω.value_mem j0 s
    · simpa [InvestmentInstance.profile, update_of_ne hm] using ω.others_mem s m hm
  have hprof : ∀ j s, ω.profile j s = update (base s) ω.investor (ω.value j s) := by
    intro j s; simp [hbase, InvestmentInstance.profile, update_idem]
  -- utilities
  obtain ⟨U, hU⟩ : ∃ U : S → (O → ℝ) → ℝ,
      ∀ s z, U s z = util x p (base s) (ω.feas s) ω.investor z := ⟨_, fun _ _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : S → (O → ℝ) → ℝ,
      ∀ s z, u s z = nutil x p (base s) (ω.feas s) ω.investor z := ⟨_, fun _ _ => rfl⟩
  have hpay : ∀ j, ω.payoff x p j = ∑ s, ω.prob s * U s (ω.value j s) - ω.cost j := by
    intro j; unfold InvestmentInstance.payoff
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hU, hprof]; rfl
  have hUu : ∀ s z, U s z = u s z + U s (P.lower ω.investor) := by
    intro s z; rw [hu, hU, hU, nutil]; ring
  -- `E j`: expected normalized utility net of cost
  obtain ⟨E, hE⟩ : ∃ E : J → ℝ, ∀ j, E j = ∑ s, ω.prob s * u s (ω.value j s) - ω.cost j :=
    ⟨_, fun _ => rfl⟩
  have hpayE : ∀ j, ω.payoff x p j = E j + ∑ s, ω.prob s * U s (P.lower ω.investor) := by
    intro j
    rw [hpay, hE]
    simp only [hUu _ (ω.value j _), mul_add, Finset.sum_add_distrib]
    ring
  have hE0 : 0 ≤ E j0 := by
    rw [hE, hj0, sub_zero]
    exact Finset.sum_nonneg fun s _ => mul_nonneg (ω.prob_nonneg s) (by
      rw [hu]; exact hT.nutil_nonneg (hbase_mem s) (ω.feas_mem s) (ω.value_mem j0 s))
  have key : ∀ j ∈ ω.bestResponses x p, ∀ j', β * ω.optNetWelfare j' ≤ ω.algNetWelfare x j := by
    intro j hj j'
    have hjj' : E j' ≤ E j := by have := hj j'; rw [hpayE, hpayE] at this; linarith
    have hjj0 : E j0 ≤ E j := by have := hj j0; rw [hpayE, hpayE] at this; linarith
    have hβE : β * E j' ≤ E j := by
      rcases le_total (E j') 0 with hn | hn
      · nlinarith
      · nlinarith
    have hpiv : ∀ s, ω.prob s * (β * (optWelfare (ω.profile j' s) (ω.feas s)
          - u s (ω.value j' s)))
        ≤ ω.prob s * (algWelfare x (ω.profile j s) (ω.feas s) - u s (ω.value j s)) := by
      intro s
      refine mul_le_mul_of_nonneg_left ?_ (ω.prob_nonneg s)
      rw [hprof, hprof, hu, hu]
      exact h (base s) (hbase_mem s) (ω.feas s) (ω.feas_mem s) ω.investor (ω.value j s)
        (ω.value_mem j s) (ω.value j' s) (ω.value_mem j' s)
    have hsum := Finset.sum_le_sum fun s (_ : s ∈ univ) => hpiv s
    have e1 : ∑ s, ω.prob s * (algWelfare x (ω.profile j s) (ω.feas s) - u s (ω.value j s))
        = ∑ s, ω.prob s * algWelfare x (ω.profile j s) (ω.feas s)
          - ∑ s, ω.prob s * u s (ω.value j s) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
    have e2 : ∑ s, ω.prob s * (β * (optWelfare (ω.profile j' s) (ω.feas s) - u s (ω.value j' s)))
        = β * (∑ s, ω.prob s * optWelfare (ω.profile j' s) (ω.feas s)
          - ∑ s, ω.prob s * u s (ω.value j' s)) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e1, e2] at hsum
    unfold InvestmentInstance.optNetWelfare InvestmentInstance.algNetWelfare
    rw [hE, hE] at hβE
    nlinarith
  -- conclude with the extremal investments
  have : Nonempty J := ⟨j0⟩
  obtain ⟨jb, -, hjb⟩ := Finset.exists_max_image univ (ω.payoff x p) ⟨j0, mem_univ _⟩
  have hBRne : (ω.bestResponses x p).Nonempty := ⟨jb, fun j' => hjb j' (mem_univ _)⟩
  obtain ⟨js, -, hjs⟩ := Finset.exists_max_image univ ω.optNetWelfare ⟨j0, mem_univ _⟩
  have hopt : optInvestmentWelfare ω = ω.optNetWelfare js := by
    apply le_antisymm
    · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact hjs j (mem_univ _))
    · exact le_csSup (Set.toFinite _).bddAbove ⟨js, rfl⟩
  rw [hopt]
  apply le_csInf (hBRne.image _)
  rintro _ ⟨j, hj, rfl⟩
  exact key j hj js

/-! ### Theorem 2.9: the guarantee for certain investment bounds all externalities -/

/-- In a truthful mechanism, a `β`-approximation for certain investment satisfies the bound of
Definition 2.8 for every change of value, confirming or not (the paper's proof of Theorem 2.9
does not use the confirming property). -/
theorem externality_bound_of_certain [Fintype O] {β : ℝ} (hβ : 0 ≤ β)
    (h : CertainInvApprox x p β) {v : Profile N O} (hv : v ∈ P.Dom) {A : Set (N → O)}
    (hA : A ∈ P.feasible) (n : N) {w : O → ℝ} (hw : w ∈ P.Values n) :
    β * optWelfare v A - algWelfare x v A ≤ externality x p n w v A := by
  set c := util x p v A n w - util x p v A n (v n) with hc
  let val : Fin 2 → O → ℝ := ![v n, w]
  have hval : ∀ j, val j ∈ P.Values n := by
    intro j; fin_cases j
    · exact hv n
    · exact hw
  let ω : InvestmentInstance P Unit (Fin 2) :=
    { prob := fun _ => 1
      prob_nonneg := fun _ => zero_le_one
      prob_sum := by simp
      investor := n
      value := fun j _ => val j
      cost := ![0, c]
      statusQuo := ⟨0, rfl⟩
      others := fun _ => v
      feas := fun _ => A
      value_mem := fun j _ => hval j
      others_mem := fun _ m _ => hv m
      feas_mem := fun _ => hA }
  have key := h Unit (Fin 2) rfl ω
  have hpay : ∀ j, ω.payoff x p j = util x p v A n (v n) := by
    intro j
    fin_cases j <;> simp [ω, val, InvestmentInstance.payoff, InvestmentInstance.profile, hc, util]
  have hBR1 : (1 : Fin 2) ∈ ω.bestResponses x p := fun j' => by rw [hpay, hpay]
  have h1 : investmentWelfare x p ω ≤ algWelfare x (update v n w) A - c := by
    refine csInf_le (Set.toFinite _).bddBelow ⟨1, hBR1, ?_⟩
    simp [ω, val, InvestmentInstance.algNetWelfare, InvestmentInstance.profile]
  have h2 : optWelfare v A ≤ optInvestmentWelfare ω := by
    refine le_csSup (Set.toFinite _).bddAbove ⟨0, ?_⟩
    simp [ω, val, InvestmentInstance.optNetWelfare, InvestmentInstance.profile]
  have hid := algWelfare_update_sub x p v A n w
  have hc' : c = (w (x.toFun (update v n w) A n) - p (update v n w) A n)
      - (v n (x.toFun v A n) - p v A n) := by simp [hc, util]
  have := mul_le_mul_of_nonneg_left h2 hβ
  linarith

/-- Theorem 2.9. -/
theorem bounded_of_certain [Fintype O] {β : ℝ} (hβ : 0 ≤ β) (h : CertainInvApprox x p β) :
    BoundedConfirmingExternalities x p β :=
  fun _ hv _ hA n _ hw _ => externality_bound_of_certain hβ h hv hA n hw

/-! ### Theorem 2.10: bounded confirming externalities give the pivotal bound -/

lemma le_of_forall_eps_add_mul {X Y C : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → X + ε * C ≤ Y) :
    X ≤ Y := by
  by_contra hlt
  push Not at hlt
  have hδ : 0 < X - Y := by linarith
  have hD : 0 < 2 * (|C| + 1) := by positivity
  set ε := min 1 ((X - Y) / (2 * (|C| + 1))) with hεdef
  have hε0 : 0 < ε := lt_min one_pos (div_pos hδ hD)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ (X - Y) / (2 * (|C| + 1)) := min_le_right _ _
  have h1 := h ε hε0 hε1
  have h3 : ε * (|C| + 1) ≤ (X - Y) / 2 := by
    calc ε * (|C| + 1) ≤ (X - Y) / (2 * (|C| + 1)) * (|C| + 1) :=
          mul_le_mul_of_nonneg_right hε2 (by positivity)
      _ = (X - Y) / 2 := by field_simp
  have h4 : -(ε * C) ≤ ε * (|C| + 1) := by
    have := neg_abs_le C
    nlinarith [abs_nonneg C]
  linarith

theorem pivotalBound_of_bounded [Fintype O] (hT : Truthful x p) {β : ℝ} (hβ : 0 ≤ β)
    (h : BoundedConfirmingExternalities x p β) : PivotalBound x p β := by
  classical
  intro v hv A hA n w hw w' hw'
  set U := util x p v A n with hU
  set l := P.lower n with hl
  set K := U l with hK
  have hnu : ∀ z, nutil x p v A n z = U z - K := fun z => rfl
  simp only [hnu]
  set f : (O → ℝ) → O := fun z => x.toFun (update v n z) A n with hf
  let R : O → Prop := fun o => ∃ z ∈ P.Values n, f z = o
  -- the threshold vector built from the price menu
  let τ : O → ℝ := fun o =>
    if hR : R o then p (update v n hR.choose) A n + K else max (w o) (w' o)
  have hτR : ∀ z ∈ P.Values n, τ (f z) = p (update v n z) A n + K := by
    intro z hz
    have hR : R (f z) := ⟨z, hz, rfl⟩
    simp only [τ, dite_eq_left hR]
    congr 1
    exact hT.payment_eq_of_outcome_eq hv hA hR.choose_spec.1 hz hR.choose_spec.2
  have hIC : ∀ z ∈ P.Values n, ∀ y ∈ P.Values n, z (f y) - p (update v n y) A n ≤ U z :=
    fun z hz y hy => hT.le_util hv hA hz hy
  have hUf : ∀ z, U z = z (f z) - p (update v n z) A n := fun z => rfl
  have hF2 : ∀ z ∈ P.Values n, ∀ y ∈ P.Values n, z (f y) - τ (f y) ≤ U z - K := by
    intro z hz y hy; rw [hτR y hy]; linarith [hIC z hz y hy]
  have hF3 : ∀ z ∈ P.Values n, U z - K = z (f z) - τ (f z) := by
    intro z hz; rw [hτR z hz, hUf z]; ring
  have hu0 : ∀ z ∈ P.Values n, K ≤ U z := by
    intro z hz; have := hT.nutil_nonneg hv hA hz; rw [hnu] at this; linarith
  have hF2' : ∀ z ∈ P.Values n, (∀ o, z o ≤ max (w o) (w' o)) → ∀ o, z o - τ o ≤ U z - K := by
    intro z hz hmax o
    by_cases hR : R o
    · obtain ⟨y, hy, rfl⟩ := hR; exact hF2 z hz y hy
    · simp only [τ, dite_eq_right hR]; linarith [hmax o, hu0 z hz]
  have hτmem : τ ∈ P.Values n := by
    intro o
    by_cases hR : R o
    · obtain ⟨y, hy, rfl⟩ := hR
      have h1 : l (f y) ≤ τ (f y) := by rw [hτR y hy]; linarith [hIC l (P.lower_mem n) y hy]
      have h2 : τ (f y) ≤ y (f y) := by linarith [hF3 y hy, hu0 y hy]
      exact (P.ordConnected n (f y)).out (P.lower_mem n _) (hy _) ⟨h1, h2⟩
    · simp only [τ, dite_eq_right hR]
      rcases le_total (w o) (w' o) with h' | h'
      · rw [max_eq_right h']; exact hw' o
      · rw [max_eq_left h']; exact hw o
  -- an optimal allocation at the threshold vector
  have hAne := x.feasible_nonempty hv hA
  obtain ⟨aS, haS, haSopt⟩ := exists_optWelfare_eq (update v n τ) hAne
  -- Step 1: `β W*(τ) ≤ W_x(w) - u(w)`.
  have step1 : β * optWelfare (update v n τ) A ≤ algWelfare x (update v n w) A - (U w - K) := by
    refine le_of_forall_eps_add_mul (C := β * (w (aS n) - τ (aS n)) - (U w - K)) ?_
    intro ε hε0 hε1
    set z : O → ℝ := fun o => ε * w o + (1 - ε) * τ o with hz
    have hzmem : z ∈ P.Values n := by
      intro o
      refine P.mem_of_between (hτmem o) (hw o) ?_ ?_
      · rcases le_total (τ o) (w o) with h' | h'
        · rw [min_eq_left h']; simp only [hz]; nlinarith
        · rw [min_eq_right h']; simp only [hz]; nlinarith
      · rcases le_total (τ o) (w o) with h' | h'
        · rw [max_eq_right h']; simp only [hz]; nlinarith
        · rw [max_eq_left h']; simp only [hz]; nlinarith
    have hzτ : ∀ o, z o - τ o = ε * (w o - τ o) := fun o => by simp only [hz]; ring
    set a := f z with ha
    have hUz : U z - K = ε * (w a - τ a) := by rw [hF3 z hzmem, hzτ]
    have hwa0 : 0 ≤ w a - τ a := by
      have := hu0 z hzmem
      have h' : 0 ≤ ε * (w a - τ a) := by linarith
      exact nonneg_of_mul_nonneg_right (by linarith) hε0
    have hF5 : ∀ o, w o - τ o ≤ w a - τ a := by
      intro o
      by_cases hR : R o
      · obtain ⟨y, hy, rfl⟩ := hR
        have h1 := hF2 z hzmem y hy
        rw [hUz, hzτ] at h1
        exact le_of_mul_le_mul_left h1 hε0
      · have : τ o = max (w o) (w' o) := by simp only [τ, dite_eq_right hR]
        rw [this]; linarith [le_max_left (w o) (w' o)]
    have hF6 : U w - K = w a - τ a := by
      apply le_antisymm
      · rw [hF3 w hw]; exact hF5 _
      · obtain ⟨y, hy, hya⟩ : R a := ⟨z, hzmem, rfl⟩
        have := hF2 w hw y hy; rw [hya] at this; exact this
    -- the change from `z` to `w` confirms `a`
    have hconf : Confirms ((update v n z) n) w (x.toFun (update v n z) A n) := by
      intro o
      simp only [update_self]
      change w o - z o ≤ w a - z a
      have e : ∀ o, w o - z o = (1 - ε) * (w o - τ o) := fun o => by simp only [hz]; ring
      rw [e, e]
      exact mul_le_mul_of_nonneg_left (hF5 o) (by linarith)
    have hb := h (update v n z) (P.update_mem_dom hv hzmem) A hA n w hw hconf
    have hid := algWelfare_update_sub x p (update v n z) A n w
    simp only [update_idem, update_self] at hid
    have hUz' : U z = z (x.toFun (update v n z) A n) - p (update v n z) A n := rfl
    -- `W*(z) ≥ W*(τ) + ε (w - τ)(aS n)`
    have hopt : optWelfare (update v n τ) A + ε * (w (aS n) - τ (aS n))
        ≤ optWelfare (update v n z) A := by
      have h1 := welfare_le_optWelfare (update v n z) haS
      have h2 := welfare_update_sub v n z τ aS
      rw [← haSopt, ← hzτ]; linarith
    have hβopt := mul_le_mul_of_nonneg_left hopt hβ
    have hUw : U w = w (x.toFun (update v n w) A n) - p (update v n w) A n := rfl
    have hUz2 : U z - K = ε * (U w - K) := by rw [hUz, hF6]
    linarith
  -- Step 2: `W*(w') - u(w') ≤ W*(τ)`.
  have step2 : optWelfare (update v n w') A - (U w' - K) ≤ optWelfare (update v n τ) A := by
    have : optWelfare (update v n w') A ≤ optWelfare (update v n τ) A + (U w' - K) := by
      refine optWelfare_le _ hAne fun a ha => ?_
      have h1 := welfare_le_optWelfare (update v n τ) ha
      have h2 := welfare_update_sub v n w' τ a
      have h3 := hF2' w' hw' (fun o => le_max_right _ _) (a n)
      linarith
    linarith
  calc β * (optWelfare (update v n w') A - (U w' - K))
      ≤ β * optWelfare (update v n τ) A := mul_le_mul_of_nonneg_left step2 hβ
    _ ≤ _ := step1

end InvestmentGuarantees
