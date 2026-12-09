/-
Copyright (c) 2026 Arthur Freitas Ramos. Released under the Apache 2.0 license.
-/
module

import InvestmentGuarantees

/-!
# Public API tests

Checks, through the single public entry point `import InvestmentGuarantees`, that the main
results are reachable with the advertised statements, that the satisficing algorithm can be
instantiated (tie-breaking rules exist), and that the definitions behave as expected on small
inputs.
-/

open InvestmentGuarantees InvestmentGuarantees.Knapsack InvestmentGuarantees.Knapsack.TableI

section General

variable {N O : Type} [Fintype N] [DecidableEq N] [Fintype O] {P : Problem N O}
  {x : Algorithm P} {p : PaymentRule N O} {β : ℝ}

-- Corollary 2.11: all three pairwise implications.
example (hW : WeaklyMonotone x) (hT : Truthful x p) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    InvApprox x p β ↔ BoundedConfirmingExternalities x p β :=
  (corollary_2_11 hW hT h0 h1).out 1 3

example (hW : WeaklyMonotone x) (hT : Truthful x p) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    CertainInvApprox x p β ↔ BoundedConfirmingExternalities x p β :=
  (corollary_2_11 hW hT h0 h1).out 2 3

-- Theorem 2.13 with Proposition 2.5: for XCONE algorithms the two guarantees coincide.
example (hW : WeaklyMonotone x) (hT : Truthful x p) (h0 : 0 ≤ β) (h1 : β ≤ 1) (hX : XCONE x p) :
    InvApprox x p β ↔ AllocApprox x β :=
  invApprox_iff_allocApprox_of_xcone hW hT h0 h1 hX

-- XCONE does not depend on the truthful payment rule.
example {p' : PaymentRule N O} (hW : WeaklyMonotone x) (hT : Truthful x p)
    (hT' : Truthful x p') : XCONE x p ↔ XCONE x p' :=
  xcone_iff_of_truthful hW hT hT'

-- Lemma 2.2, both directions, for every problem.
example : WeaklyMonotone x ↔ ∃ p : PaymentRule N O, Truthful x p :=
  InvestmentGuarantees.weaklyMonotone_iff_exists_truthful

-- The existence direction, with an explicit payment rule.
example (hW : WeaklyMonotone x) : Truthful x (truthfulPayment x) := truthful_truthfulPayment hW

-- Corollary 2.11 as stated in the paper: weak monotonicity is the only hypothesis.
example (hW : WeaklyMonotone x) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    (∃ p : PaymentRule N O, Truthful x p) ∧ ∀ p : PaymentRule N O, Truthful x p →
      [InvApprox x p β, CertainInvApprox x p β, BoundedConfirmingExternalities x p β].TFAE :=
  corollary_2_11_of_weaklyMonotone hW h0 h1

-- The investment guarantee of a weakly monotone algorithm in the constructed mechanism.
example (hW : WeaklyMonotone x) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    InvApprox x (truthfulPayment x) β ↔ CertainInvApprox x (truthfulPayment x) β :=
  invApprox_iff_certainInvApprox hW (truthful_truthfulPayment hW) h0 h1

-- Single bidder: weak monotonicity on a product of intervals gives a potential.
example {O' : Type} [Fintype O'] [DecidableEq O'] (I : O' → Set ℝ) (f : (O' → ℝ) → O')
    (hW : SinglePlayer.WMon I f) (hI : ∀ o, (I o).OrdConnected) (hb : ∀ o, BddBelow (I o))
    (hne : ∀ o, (I o).Nonempty) :
    ∃ U : (O' → ℝ) → ℝ, ∀ u ∈ SinglePlayer.Box I, ∀ w ∈ SinglePlayer.Box I,
      U u + (w (f u) - u (f u)) ≤ U w :=
  SinglePlayer.exists_potential hW hI hb hne

-- Every weakly monotone algorithm in a truthful mechanism is a 0-approximation for investment.
example (hW : WeaklyMonotone x) (hT : Truthful x p) : InvApprox x p 0 := invApprox_zero hW hT

end General

-- Lemma 2.2 for the knapsack problem (threshold payments). With both namespaces open the
-- general and the knapsack versions share a name, so both are written qualified.
example {N : Type} [Fintype N] [DecidableEq N] (x : Algorithm (problem N)) :
    WeaklyMonotone x ↔ ∃ p : PaymentRule N Bool, Truthful x p :=
  Knapsack.weaklyMonotone_iff_exists_truthful

-- The general construction also applies to the knapsack problem, whose value sets include an
-- unbounded interval (`V n true = [0, ∞)`) and a single point (`V n false = {0}`).
example {N : Type} [Fintype N] [DecidableEq N] (T : TieBreaking N) :
    Truthful (satisficing T) (truthfulPayment (satisficing T)) :=
  truthful_truthfulPayment (satisficing_weaklyMonotone T)

-- Corollary 2.11 with weak monotonicity only, on Table I's satisficing algorithm.
example (T : TieBreaking (Fin 3)) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    InvApprox (satisficing T) (truthfulPayment (satisficing T)) β ↔
      BoundedConfirmingExternalities (satisficing T) (truthfulPayment (satisficing T)) β :=
  ((corollary_2_11_of_weaklyMonotone (satisficing_weaklyMonotone T) h0 h1).2 _
    (truthful_truthfulPayment (satisficing_weaklyMonotone T))).out 1 3

-- The satisficing algorithm can be instantiated on Table I's three bidders.
example : Nonempty (TieBreaking (Fin 3)) := TieBreaking.nonempty

-- Table I: the conclusions for the threshold mechanism, at ε = 1/2.
example (T : TieBreaking (Fin 3)) :
    investmentWelfare (satisficing T) (thresholdPayment (satisficing T))
        (ω (1 / 2) (by norm_num)) = 1 ∧
      optInvestmentWelfare (ω (1 / 2) (by norm_num)) = 2 := by
  obtain ⟨-, h1, h2⟩ := tableI_welfare T (satisficing_truthful T) (1 / 2) (by norm_num)
    (by norm_num)
  exact ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩

-- The zero investment guarantee in the threshold mechanism.
example (T : TieBreaking (Fin 3)) : ¬ InvApprox (satisficing T) (thresholdPayment (satisficing T))
    (1 / 1000) :=
  satisficing_not_invApprox T (satisficing_truthful T) (by norm_num)

-- Definitions on small inputs.
example : vec 3 true = 3 ∧ vec 3 false = 0 := ⟨rfl, rfl⟩
example : welfare (prof ![1, 2, 3]) ![true, false, true] = 4 := by
  rw [welfare_prof]; norm_num
example : (![true, true, false] : Fin 3 → Bool) ∈ A := packAB_mem
example : (![false, true, true] : Fin 3 → Bool) ∉ A := fun h =>
  not_both _ h ⟨rfl, rfl⟩
example : optWelfare (prof (vals 1)) A = 2 := by
  rw [optWelfare_prof _ (by simp [vals]) (by simp [vals]; norm_num) (by simp [vals])]
  simp [vals]; norm_num
