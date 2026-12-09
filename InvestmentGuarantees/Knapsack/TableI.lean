/-
Copyright (c) 2026 Arthur Freitas Ramos. Released under the Apache 2.0 license.
-/
module

public import InvestmentGuarantees.Knapsack.Satisficing
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Order.Filter.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Table I: the satisficing algorithm has investment guarantee `0`

Table I of the paper: three bidders `A, B, C` (here `0, 1, 2`), capacity `1`, sizes
`0.4, 0.6, 0.5` and values `ε, 1, 0.5`. Bidder `A` can invest `200` to raise its value from `ε`
to `200 + 2ε`.

For `0 < ε ≤ 1` (the paper says `ε > 0`; `ε < 148.5` is the cutoff for packing `A` and `B`
before the investment and only `A` after it, and `ε ≤ 1` suffices as `ε → 0`), for every
tie-breaking rule and **every** payment rule `p` making the satisficing algorithm truthful:
* `A` is packed both without and with the investment, so (taxation principle) it pays the same
  price, and the investment is strictly profitable: it is the unique best response;
* `W̄_x(ω_ε) = 2ε` and `W̄*(ω_ε) = 1 + 2ε` (`tableI_welfare`);
* `A`'s threshold price without investment is `0` (`tableI_thresholdPrice`).

Hence the satisficing algorithm is not a `β`-approximation for investment for any `β > 0`
(`satisficing_not_invApprox`), and its investment guarantee is exactly `0`
(`satisficing_investmentGuarantee`), while its allocative guarantee is exactly `99%`
(`satisficing_allocativeGuarantee`, using also the tight instance `tight_instance`).
-/

open Finset Function Filter Topology

@[expose] public noncomputable section

namespace InvestmentGuarantees.Knapsack.TableI

set_option linter.unusedSectionVars false

lemma ite_val (b : Bool) (t : ℝ) : vec t b = if b then t else 0 := by cases b <;> rfl

lemma mem_A_iff (a : Fin 3 → Bool) : a ∈ A ↔
    (if a 0 then 2 / 5 else 0) + (if a 1 then 3 / 5 else 0) + (if a 2 then 1 / 2 else 0)
      ≤ (1 : ℝ) := by
  simp only [A, feasibleSet, Set.mem_ofPred_eq, Finset.sum_filter, Fin.sum_univ_three, q]
  simp

lemma prof_mem {t : Fin 3 → ℝ} (ht : ∀ n, 0 ≤ t n) : prof t ∈ (problem (Fin 3)).Dom :=
  fun n => vec_mem (ht n)

lemma welfare_prof (t : Fin 3 → ℝ) (a : Fin 3 → Bool) : welfare (prof t) a =
    (if a 0 then t 0 else 0) + (if a 1 then t 1 else 0) + (if a 2 then t 2 else 0) := by
  simp [welfare, Fin.sum_univ_three, prof, ite_val]

/-- `B` and `C` do not fit together. -/
lemma not_both (a : Fin 3 → Bool) (ha : a ∈ A) : ¬ (a 1 = true ∧ a 2 = true) := by
  rintro ⟨h1, h2⟩
  rw [mem_A_iff] at ha
  simp only [h1, h2, ↓reduceIte] at ha
  split_ifs at ha <;> norm_num at ha

/-- On `A`, the welfare is at most `t₀ + t₁` when `t₁ ≥ t₂` (all values nonnegative). -/
lemma welfare_le (t : Fin 3 → ℝ) (h0 : 0 ≤ t 0) (h12 : t 2 ≤ t 1) (h2 : 0 ≤ t 2)
    (a : Fin 3 → Bool) (ha : a ∈ A) : welfare (prof t) a ≤ t 0 + t 1 := by
  have hn := not_both a ha
  rw [welfare_prof]
  rcases a 0 <;> rcases h1 : a 1 <;> rcases h2' : a 2 <;> simp_all <;> linarith

/-- On `A`, a packing that does not pack `A` has welfare at most `t₁` (when `t₁ ≥ t₂ ≥ 0`). -/
lemma welfare_le_of_not_packed (t : Fin 3 → ℝ) (h12 : t 2 ≤ t 1) (h2 : 0 ≤ t 2)
    (a : Fin 3 → Bool) (ha : a ∈ A) (h0 : a 0 = false) : welfare (prof t) a ≤ t 1 := by
  have hn := not_both a ha
  rw [welfare_prof, h0]
  rcases h1 : a 1 <;> rcases h2' : a 2 <;> simp_all <;> linarith

/-- The packing `{A, B}`. -/
def packAB : Fin 3 → Bool := ![true, true, false]

lemma packAB_mem : packAB ∈ A := by rw [mem_A_iff]; simp [packAB]; norm_num

lemma welfare_packAB (t : Fin 3 → ℝ) : welfare (prof t) packAB = t 0 + t 1 := by
  rw [welfare_prof]; simp [packAB]

lemma optWelfare_prof (t : Fin 3 → ℝ) (h0 : 0 ≤ t 0) (h12 : t 2 ≤ t 1) (h2 : 0 ≤ t 2) :
    optWelfare (prof t) A = t 0 + t 1 :=
  le_antisymm (optWelfare_le _ ⟨_, packAB_mem⟩ (welfare_le t h0 h12 h2))
    (welfare_packAB t ▸ welfare_le_optWelfare _ packAB_mem)

variable (T : TieBreaking (Fin 3))

/-- Without investment (`A`'s value `s ∈ (0, 1]`), the satisficing algorithm optimizes exactly and
packs `{A, B}`, for welfare `1 + s`. -/
lemma before (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (satisficing T).toFun (prof (vals s)) A 0 = true ∧
      algWelfare (satisficing T) (prof (vals s)) A = 1 + s := by
  have hns : ¬ Satisfices T (prof (vals s)) := by
    unfold Satisfices total
    intro h
    have hm : ∀ m, prof (vals s) m true ≤ 1 := by
      intro m; fin_cases m <;> simp [prof, vals] <;> linarith
    have h2 := hm (T.top (packVals (prof (vals s))))
    have h3 : ∑ n, prof (vals s) n true = s + 3 / 2 := by
      simp [Fin.sum_univ_three, prof, vals]; ring
    rw [h3] at h
    linarith
  have hx : (satisficing T).toFun (prof (vals s)) A = T.opt (prof (vals s)) A := by
    change satisficingRule T _ _ = _
    simp [satisficingRule, hns]
  have hAne : A.Nonempty := ⟨_, packAB_mem⟩
  have hopt := T.le_opt (prof (vals s)) A hAne packAB packAB_mem
  rw [welfare_packAB] at hopt
  have hle := welfare_le (vals s) (by simp [vals]; linarith) (by simp [vals]; norm_num)
    (by simp [vals]) _ (T.opt_mem (prof (vals s)) A hAne)
  refine ⟨?_, ?_⟩
  · rw [hx]
    by_contra h
    rw [Bool.not_eq_true] at h
    have := welfare_le_of_not_packed (vals s) (by simp [vals]; norm_num) (by simp [vals]) _
      (T.opt_mem (prof (vals s)) A hAne) h
    simp [vals] at hopt this
    linarith
  · unfold algWelfare; rw [hx]
    simp [vals] at hopt hle ⊢
    linarith

/-- With investment (`A`'s value `200 + 2ε`), the satisficing algorithm packs only `A`. -/
lemma after (ε : ℝ) (hε : 0 ≤ ε) :
    (satisficing T).toFun (prof (vals (200 + 2 * ε))) A 0 = true ∧
      algWelfare (satisficing T) (prof (vals (200 + 2 * ε))) A = 200 + 2 * ε := by
  set v := prof (vals (200 + 2 * ε))
  have htop0 := T.le_top (packVals v) 0
  have htop : T.top (packVals v) = 0 := by
    generalize hm : T.top (packVals v) = m at htop0
    fin_cases m
    · rfl
    · simp [packVals, v, prof, vals] at htop0; linarith
    · simp [packVals, v, prof, vals] at htop0; linarith
  have hs : Satisfices T v := by
    unfold Satisfices total
    rw [htop]
    have h3 : ∑ n, v n true = 200 + 2 * ε + 3 / 2 := by
      simp [Fin.sum_univ_three, v, prof, vals]; ring
    rw [h3]
    simp [v, prof, vals]
    linarith
  have hx : (satisficing T).toFun v A = single 0 := by
    change satisficingRule T _ _ = _
    simp [satisficingRule, hs, htop]
  refine ⟨by rw [hx]; simp [single], ?_⟩
  unfold algWelfare; rw [hx, welfare_single (prof_mem (vals_nonneg (by linarith)))]
  simp [prof, vals]

lemma ω_profile (ε : ℝ) (hε : 0 ≤ ε) (j : Bool) (s : Unit) :
    (ω ε hε).profile j s = prof (vals (cond j (200 + 2 * ε) ε)) := by
  funext n
  fin_cases n <;> simp [ω, InvestmentInstance.profile, prof, vals]

/-- **Table I.** For `0 < ε ≤ 1` and every truthful mechanism `(x, p)` built on the satisficing
algorithm `x` (any tie-breaking): investing is the unique best response, the welfare from
selfish investment is `2ε`, and the optimal net welfare is `1 + 2ε`. -/
theorem tableI_welfare {p : PaymentRule (Fin 3) Bool} (hT : Truthful (satisficing T) p)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (ω ε hε0.le).bestResponses (satisficing T) p = {true} ∧
      investmentWelfare (satisficing T) p (ω ε hε0.le) = 2 * ε ∧
      optInvestmentWelfare (ω ε hε0.le) = 1 + 2 * ε := by
  have hb := before T ε hε0 hε1
  have ha := after T ε hε0.le
  -- same outcome, hence same price (taxation principle)
  have hpay : p (prof (vals ε)) A 0 = p (prof (vals (200 + 2 * ε))) A 0 := by
    have h := hT.payment_eq_of_outcome_eq (v := prof (vals 0)) (prof_mem (vals_nonneg le_rfl))
      A_mem (n := 0) (w := vec ε) (w' := vec (200 + 2 * ε)) (vec_mem hε0.le)
      (vec_mem (by linarith))
    have e1 : update (prof (vals 0)) 0 (vec ε) = prof (vals ε) := by
      funext n; fin_cases n <;> simp [prof, vals]
    have e2 : update (prof (vals 0)) 0 (vec (200 + 2 * ε)) = prof (vals (200 + 2 * ε)) := by
      funext n; fin_cases n <;> simp [prof, vals]
    rw [e1, e2] at h
    exact h (by rw [hb.1, ha.1])
  have hpayoff : ∀ j, (ω ε hε0.le).payoff (satisficing T) p j =
      cond j (200 + 2 * ε - p (prof (vals (200 + 2 * ε))) A 0 - 200)
        (ε - p (prof (vals ε)) A 0) := by
    intro j
    cases j <;> simp only [InvestmentInstance.payoff, ω_profile] <;> simp [ω, hb.1, ha.1]
  have hBR : (ω ε hε0.le).bestResponses (satisficing T) p = {true} := by
    ext j
    simp only [InvestmentInstance.bestResponses, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hj
      rw [Bool.not_eq_true] at hj
      have := h true
      rw [hj, hpayoff, hpayoff] at this
      simp at this
      linarith
    · rintro rfl j'
      rw [hpayoff, hpayoff]
      cases j' <;> simp <;> linarith
  refine ⟨hBR, ?_, ?_⟩
  · rw [investmentWelfare, hBR, Set.image_singleton, csInf_singleton]
    simp only [InvestmentInstance.algNetWelfare, ω_profile]
    simp [ω, ha.2]
  · have hopt : ∀ j, (ω ε hε0.le).optNetWelfare j = cond j (1 + 2 * ε) (1 + ε) := by
      intro j
      cases j
      · simp only [InvestmentInstance.optNetWelfare, ω_profile]
        simp only [ω, Bool.cond_false, Finset.univ_unique, Finset.sum_singleton, one_mul,
          optWelfare_prof (vals ε) (by simp [vals]; linarith) (by simp [vals]; norm_num)
            (by simp [vals])]
        simp [vals]; ring
      · simp only [InvestmentInstance.optNetWelfare, ω_profile]
        simp only [ω, Bool.cond_true, Finset.univ_unique, Finset.sum_singleton, one_mul,
          optWelfare_prof (vals (200 + 2 * ε)) (by simp [vals]; linarith)
            (by simp [vals]; norm_num) (by simp [vals])]
        simp [vals]; ring
    apply le_antisymm
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨j, rfl⟩
      rw [hopt]; cases j <;> simp <;> linarith
    · exact le_csSup (Set.toFinite _).bddAbove ⟨true, by rw [hopt]; rfl⟩

/-- `A`'s threshold price before investing is `0` (as stated in Section 1.1). -/
theorem tableI_thresholdPrice (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    thresholdPayment (satisficing T) (prof (vals ε)) A 0 = 0 := by
  rw [thresholdPayment_of_packed (before T ε hε0 hε1).1]
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hδ' : 0 < min δ 1 := lt_min hδ one_pos
    have hmem : min δ 1 ∈ packSet (satisficing T) (prof (vals ε)) A 0 := by
      refine ⟨vec (min δ 1), vec_mem hδ'.le, ?_, rfl⟩
      have e : update (prof (vals ε)) 0 (vec (min δ 1)) = prof (vals (min δ 1)) := by
        funext n; fin_cases n <;> simp [prof, vals]
      rw [e]; exact (before T _ hδ' (min_le_right _ _)).1
    have := csInf_le (packSet_bddBelow _ _ _) hmem
    linarith [min_le_left δ 1]
  · exact le_csInf ⟨ε, vec ε, vec_mem hε0.le, by
        have e : update (prof (vals ε)) 0 (vec ε) = prof (vals ε) := by
          funext n; fin_cases n <;> simp [prof, vals]
        rw [e]; exact (before T ε hε0 hε1).1, rfl⟩
      (by rintro _ ⟨w, hw, -, rfl⟩; exact (mem_values.1 hw).1)

/-- The welfare ratio `2ε / (1 + 2ε)` of the Table I instances tends to `0` as `ε → 0⁺`. -/
theorem tableI_ratio_tendsto :
    Tendsto (fun ε : ℝ => 2 * ε / (1 + 2 * ε)) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds
  have hc : ContinuousAt (fun ε : ℝ => 2 * ε / (1 + 2 * ε)) 0 :=
    ((continuous_const.mul continuous_id).continuousAt).div
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt) (by norm_num)
  simpa using hc.tendsto

/-- The investment ratio of the Table I instances: for every truthful mechanism on the
satisficing algorithm and every `δ > 0` there is `ε ∈ (0, 1]` with `W̄_x(ω_ε) < δ W̄*(ω_ε)`. -/
theorem tableI_ratio_small {p : PaymentRule (Fin 3) Bool} (hT : Truthful (satisficing T) p)
    {δ : ℝ} (hδ : 0 < δ) : ∃ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 ∧
      investmentWelfare (satisficing T) p (ω ε hε.le) < δ * optInvestmentWelfare (ω ε hε.le) := by
  set ε := min 1 (δ / 4) with hεdef
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ δ / 4 := min_le_right _ _
  refine ⟨ε, hε0, hε1, ?_⟩
  obtain ⟨-, h1, h2⟩ := tableI_welfare T hT ε hε0 hε1
  rw [h1, h2]
  nlinarith

/-- **The satisficing algorithm has no positive investment guarantee**: for any tie-breaking
rule, any payment rule making it truthful and any `β > 0`, it is not a `β`-approximation for
investment. -/
theorem satisficing_not_invApprox {p : PaymentRule (Fin 3) Bool}
    (hT : Truthful (satisficing T) p) {β : ℝ} (hβ : 0 < β) : ¬ InvApprox (satisficing T) p β := by
  intro h
  obtain ⟨ε, hε0, -, hlt⟩ := tableI_ratio_small T hT hβ
  exact absurd (h Unit Bool (ω ε hε0.le)) (not_le.2 hlt)

/-- A tight instance for the allocative guarantee: values `(0.99, 0.01, 0)` and the sizes of
Table I. The satisficing algorithm packs only the first item (welfare `0.99`), while packing the
first two items is feasible (welfare `1`). -/
theorem tight_instance :
    algWelfare (satisficing T) (prof ![99 / 100, 1 / 100, 0]) A = 99 / 100 ∧
      optWelfare (prof ![99 / 100, 1 / 100, 0]) A = 1 := by
  set v := prof ![99 / 100, 1 / 100, 0]
  have hv : v ∈ (problem (Fin 3)).Dom := prof_mem (by intro n; fin_cases n <;> norm_num)
  have htop0 := T.le_top (packVals v) 0
  have htop : T.top (packVals v) = 0 := by
    generalize hm : T.top (packVals v) = m at htop0
    fin_cases m
    · rfl
    · simp [packVals, v, prof] at htop0; norm_num at htop0
    · simp [packVals, v, prof] at htop0; norm_num at htop0
  have hs : Satisfices T v := by
    unfold Satisfices total
    rw [htop]
    simp [Fin.sum_univ_three, v, prof]
    norm_num
  have hx : (satisficing T).toFun v A = single 0 := by
    change satisficingRule T _ _ = _
    simp [satisficingRule, hs, htop]
  refine ⟨?_, ?_⟩
  · unfold algWelfare; rw [hx, welfare_single hv]; simp [v, prof]
  · rw [optWelfare_prof _ (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- **The allocative guarantee of the satisficing algorithm is exactly `99%`**: `99/100` is the
largest `β ∈ [0, 1]` for which it is a `β`-approximation for allocation (on the three-bidder
knapsack problem). -/
theorem satisficing_allocativeGuarantee :
    IsGreatest {β : ℝ | 0 ≤ β ∧ β ≤ 1 ∧ AllocApprox (satisficing T) β} (99 / 100) := by
  refine ⟨⟨by norm_num, by norm_num, satisficing_allocApprox T⟩, ?_⟩
  rintro β ⟨-, -, hβ⟩
  have h := hβ (prof ![99 / 100, 1 / 100, 0]) (prof_mem (by intro n; fin_cases n <;> norm_num))
    A A_mem
  rw [(tight_instance T).1, (tight_instance T).2] at h
  linarith

/-- Every weakly monotone algorithm (in a truthful mechanism) is a `0`-approximation for
investment. -/
theorem invApprox_zero {N O : Type} [Fintype N] [DecidableEq N] [Fintype O] {P : Problem N O}
    {x : Algorithm P} {p : PaymentRule N O} (hW : WeaklyMonotone x) (hT : Truthful x p) :
    InvApprox x p 0 := by
  refine ((corollary_2_11 hW hT le_rfl zero_le_one).out 1 3).2 ?_
  intro v hv A hA n w hw hc
  rw [externality_eq_of_confirms hW hT hv hA hw hc]
  have : 0 ≤ welfare v (x.toFun (update v n w) A) :=
    Finset.sum_nonneg fun m _ => P.nonneg m _ (hv m _)
  simp only [algWelfare, zero_mul, zero_sub]
  linarith

/-- **The investment guarantee of the satisficing algorithm is exactly `0`**: for every
tie-breaking rule and every truthful mechanism built on it, `0` is the largest `β ∈ [0, 1]` for
which it is a `β`-approximation for investment. -/
theorem satisficing_investmentGuarantee {p : PaymentRule (Fin 3) Bool}
    (hT : Truthful (satisficing T) p) :
    IsGreatest {β : ℝ | 0 ≤ β ∧ β ≤ 1 ∧ InvApprox (satisficing T) p β} 0 := by
  refine ⟨⟨le_rfl, zero_le_one, invApprox_zero (satisficing_weaklyMonotone T) hT⟩, ?_⟩
  rintro β ⟨hβ0, -, hβ⟩
  by_contra hlt
  exact satisficing_not_invApprox T hT (lt_of_not_ge hlt) hβ

end InvestmentGuarantees.Knapsack.TableI
