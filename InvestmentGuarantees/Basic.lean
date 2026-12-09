/-
Copyright (c) 2026 Arthur Freitas Ramos. Released under the Apache 2.0 license.
-/
module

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
# Algorithmic mechanism design with investment: the model

This file sets up the model of Section 2 of

> M. Akbarpour, S. D. Kominers, K. M. Li, S. Li, P. Milgrom,
> *Algorithmic Mechanism Design With Investment*, Econometrica 91(6) (2023), 1969–2003,
> doi:10.3982/ECTA19559.

* `Problem N O`: an allocation problem (Section 2.1, Assumption 2.1). A finite set of bidders
  `N`, a finite set of outcomes `O`, for every bidder `n` and outcome `o` a nonempty closed
  interval `V n o ⊆ [0, ∞)` of possible values (bounded or unbounded above, possibly a single
  point), and a family `feasible` of feasible sets `A ⊆ O^N`. The instances of the problem are
  all `(v, A)` with `A ∈ feasible` and `v ∈ ∏ₙ ∏ₒ V n o` (the product structure of
  Assumption 2.1).
* `Algorithm P`: a deterministic allocation algorithm, i.e. a function selecting a feasible
  allocation `x v A ∈ A` for every instance.
* `algWelfare`, `optWelfare`: `W_x(v, A)` and `W*(v, A)`.
* `WeaklyMonotone` (inequality (1)), `Truthful`, `AllocApprox` (β-approximation for allocation).
* `externality` (expression (2)), `Confirms` (inequality (3)),
  `BoundedConfirmingExternalities` (Definition 2.8), `XCONE` (Definition 2.12).
* `InvestmentInstance`, `bestResponses`, `investmentWelfare` (`W̄_x`), `optInvestmentWelfare`
  (`W̄*`), `InvApprox` (β-approximation for investment) and `CertainInvApprox`
  (β-approximation for certain investment), Section 2.4.

Payment rules are explicit: the paper defines best responses with respect to a truthful
mechanism `(x, p)` and then suppresses `p` (Lemma 2.3); here `p` is an argument and the
independence from `p` is proved (`InvestmentGuarantees.invApprox_iff_of_truthful`).
-/

open Finset Function

@[expose] public noncomputable section

namespace InvestmentGuarantees

/-- A value profile: `v n o` is bidder `n`'s value for outcome `o`. -/
abbrev Profile (N O : Type) : Type := N → O → ℝ

/-- An allocation problem (Section 2.1). For every bidder `n` and outcome `o`, `V n o` is a
nonempty closed interval of `ℝ≥0` (a closed, order-connected, nonempty subset of `[0, ∞)`).
`feasible` is the family of feasible sets `A ⊆ O^N` of the problem. The set of instances is
`{(v, A) | A ∈ feasible, ∀ n o, v n o ∈ V n o}` (Assumption 2.1). -/
structure Problem (N O : Type) where
  /-- The interval of possible values of bidder `n` for outcome `o`. -/
  V : N → O → Set ℝ
  isClosed : ∀ n o, IsClosed (V n o)
  ordConnected : ∀ n o, (V n o).OrdConnected
  nonempty : ∀ n o, (V n o).Nonempty
  nonneg : ∀ n o, V n o ⊆ Set.Ici 0
  /-- The feasible sets of allocations that occur in instances of the problem. -/
  feasible : Set (Set (N → O))

namespace Problem

variable {N O : Type} (P : Problem N O)

/-- `Vₙ = ∏ₒ V n o`: the possible value vectors of bidder `n`. -/
def Values (n : N) : Set (O → ℝ) := {w | ∀ o, w o ∈ P.V n o}

/-- The value profiles of the problem, `∏ₙ Vₙ`. -/
def Dom : Set (Profile N O) := {v | ∀ n, v n ∈ P.Values n}

end Problem

variable {N O : Type} [Fintype N] [DecidableEq N]

/-- Welfare `∑ₙ vₙ · aₙ` of allocation `a` at value profile `v`. -/
def welfare (v : Profile N O) (a : N → O) : ℝ := ∑ n, v n (a n)

/-- Optimal welfare `W*(v, A) = max_{a ∈ A} ∑ₙ vₙ · aₙ` (a maximum over the finite nonempty
set `A`; `sSup` of the finite set of attained welfares). -/
noncomputable def optWelfare (v : Profile N O) (A : Set (N → O)) : ℝ := sSup (welfare v '' A)

/-- A deterministic allocation algorithm for the problem `P`: it selects a feasible allocation
`x v A ∈ A` for every instance `(v, A)` of `P`. Its values off the instances are irrelevant. -/
structure Algorithm {N O : Type} (P : Problem N O) where
  /-- The allocation selected at value profile `v` and feasible set `A`. -/
  toFun : Profile N O → Set (N → O) → N → O
  mem : ∀ v ∈ P.Dom, ∀ A ∈ P.feasible, toFun v A ∈ A

/-- A payment rule: `p v A n` is the payment of bidder `n` (to the auctioneer) at the reported
instance `(v, A)`. -/
abbrev PaymentRule (N O : Type) : Type := Profile N O → Set (N → O) → N → ℝ

variable {P : Problem N O}

/-- Welfare of the algorithm, `W_x(v, A) = ∑ₙ vₙ · xₙ(v, A)`. -/
def algWelfare (x : Algorithm P) (v : Profile N O) (A : Set (N → O)) : ℝ :=
  welfare v (x.toFun v A)

/-- Weak monotonicity (inequality (1)): for all instances `(v, A)`, bidders `n` and
`ṽₙ ∈ Vₙ`, `[ṽₙ - vₙ] · [xₙ(ṽₙ, v₋ₙ, A) - xₙ(v, A)] ≥ 0`. -/
def WeaklyMonotone (x : Algorithm P) : Prop :=
  ∀ v ∈ P.Dom, ∀ A ∈ P.feasible, ∀ n, ∀ w ∈ P.Values n,
    0 ≤ (w (x.toFun (update v n w) A n) - v n (x.toFun (update v n w) A n))
      - (w (x.toFun v A n) - v n (x.toFun v A n))

/-- The mechanism `(x, p)` is truthful: for all instances `(v, A)`, bidders `n` and reports
`v̂ₙ ∈ Vₙ`, `vₙ · xₙ(v, A) - pₙ(v, A) ≥ vₙ · xₙ(v̂ₙ, v₋ₙ, A) - pₙ(v̂ₙ, v₋ₙ, A)`. -/
def Truthful (x : Algorithm P) (p : PaymentRule N O) : Prop :=
  ∀ v ∈ P.Dom, ∀ A ∈ P.feasible, ∀ n, ∀ w ∈ P.Values n,
    v n (x.toFun (update v n w) A n) - p (update v n w) A n ≤ v n (x.toFun v A n) - p v A n

/-- `x` is a `β`-approximation for allocation: `W_x(v, A) ≥ β W*(v, A)` on every instance. -/
def AllocApprox (x : Algorithm P) (β : ℝ) : Prop :=
  ∀ v ∈ P.Dom, ∀ A ∈ P.feasible, β * optWelfare v A ≤ algWelfare x v A

/-- The externality (expression (2)) of changing bidder `n`'s value from `vₙ` to `w` at the
instance `(v, A)` in the mechanism `(x, p)`: the change in `n`'s payment plus the change in the
other bidders' welfare, `∑_{m ≠ n} vₘ · [xₘ(w, v₋ₙ, A) - xₘ(v, A)]`. -/
def externality (x : Algorithm P) (p : PaymentRule N O) (n : N) (w : O → ℝ)
    (v : Profile N O) (A : Set (N → O)) : ℝ :=
  (p (update v n w) A n - p v A n) +
    ∑ m ∈ univ.erase n, (v m (x.toFun (update v n w) A m) - v m (x.toFun v A m))

/-- The change from `vₙ` to `w` confirms outcome `o` (inequality (3)):
`[w - vₙ] · [o - o'] ≥ 0` for all outcomes `o'`. -/
def Confirms (vn w : O → ℝ) (o : O) : Prop := ∀ o', w o' - vn o' ≤ w o - vn o

/-- Definition 2.8: `x` (in the mechanism `(x, p)`) has `β`-bounded confirming externalities:
for every instance `(v, A)`, bidder `n` and change from `vₙ` to `ṽₙ ∈ Vₙ` that confirms
`xₙ(v, A)`, `E(ṽₙ, (v, A)) ≥ β W*(v, A) - W_x(v, A)`. -/
def BoundedConfirmingExternalities (x : Algorithm P) (p : PaymentRule N O) (β : ℝ) : Prop :=
  ∀ v ∈ P.Dom, ∀ A ∈ P.feasible, ∀ n, ∀ w ∈ P.Values n, Confirms (v n) w (x.toFun v A n) →
    β * optWelfare v A - algWelfare x v A ≤ externality x p n w v A

/-- Definition 2.12: `x` (in the mechanism `(x, p)`) excludes confirming negative
externalities: every confirming change has a nonnegative externality. -/
def XCONE (x : Algorithm P) (p : PaymentRule N O) : Prop :=
  ∀ v ∈ P.Dom, ∀ A ∈ P.feasible, ∀ n, ∀ w ∈ P.Values n, Confirms (v n) w (x.toFun v A n) →
    0 ≤ externality x p n w v A

/-- An investment instance `(N, O, S, g, ι, I, ν₋ι, A)` of the problem `P` (Section 2.4), with a
finite state space `S` and the finite set of investments indexed by a finite type `J`.
Investment `j` is the pair `(νι j, cost j)` with `νι j : S → Vι` and `cost j ∈ ℝ`. The other
bidders' values in state `s` are `others s m` for `m ≠ ι` (the coordinate `ι` of `others s` is
ignored), and `feas s` is the feasible set in state `s`. Every state and investment must give an
instance of `P`. -/
structure InvestmentInstance (P : Problem N O) (S J : Type) [Fintype S] [Fintype J] where
  /-- The prior `g ∈ Δ(S)`. -/
  prob : S → ℝ
  prob_nonneg : ∀ s, 0 ≤ prob s
  prob_sum : ∑ s, prob s = 1
  /-- The investor `ι`. -/
  investor : N
  /-- Values `νι j s ∈ Vι` resulting from investment `j` in state `s`. -/
  value : J → S → O → ℝ
  /-- Cost `c` of investment `j`. -/
  cost : J → ℝ
  /-- A status quo investment with zero cost. -/
  statusQuo : ∃ j, cost j = 0
  /-- The other bidders' values `ν₋ι(s)`. -/
  others : S → Profile N O
  /-- The feasible set `A(s)`. -/
  feas : S → Set (N → O)
  value_mem : ∀ j s, value j s ∈ P.Values investor
  others_mem : ∀ s m, m ≠ investor → others s m ∈ P.Values m
  feas_mem : ∀ s, feas s ∈ P.feasible

namespace InvestmentInstance

variable {S J : Type} [Fintype S] [Fintype J] (ω : InvestmentInstance P S J)

/-- The value profile `(νι j (s), ν₋ι(s))` in state `s` after investment `j`. -/
def profile (j : J) (s : S) : Profile N O := update (ω.others s) ω.investor (ω.value j s)

/-- The investor's expected payoff from investment `j` in the mechanism `(x, p)`:
`∑ₛ g(s) [νι(s) · xι(ν(s), A(s)) - pι(ν(s), A(s))] - c`. -/
def payoff (x : Algorithm P) (p : PaymentRule N O) (j : J) : ℝ :=
  ∑ s, ω.prob s * (ω.value j s (x.toFun (ω.profile j s) (ω.feas s) ω.investor)
    - p (ω.profile j s) (ω.feas s) ω.investor) - ω.cost j

/-- `BR(x, p, ω)`: the investor's privately optimal investments. -/
def bestResponses (x : Algorithm P) (p : PaymentRule N O) : Set J :=
  {j | ∀ j', ω.payoff x p j' ≤ ω.payoff x p j}

/-- Expected welfare of the algorithm net of the cost, after investment `j`. -/
def algNetWelfare (x : Algorithm P) (j : J) : ℝ :=
  ∑ s, ω.prob s * algWelfare x (ω.profile j s) (ω.feas s) - ω.cost j

/-- Expected optimal (ex post efficient) welfare net of the cost, after investment `j`. -/
def optNetWelfare (j : J) : ℝ :=
  ∑ s, ω.prob s * optWelfare (ω.profile j s) (ω.feas s) - ω.cost j

end InvestmentInstance

/-- `W̄_x(ω)`: the minimum, over the investor's best responses, of the expected welfare of the
algorithm net of the investment cost. -/
noncomputable def investmentWelfare {S J : Type} [Fintype S] [Fintype J]
    (x : Algorithm P) (p : PaymentRule N O) (ω : InvestmentInstance P S J) : ℝ :=
  sInf (ω.algNetWelfare x '' ω.bestResponses x p)

/-- `W̄*(ω)`: the maximum over investments of the expected ex post efficient welfare net of the
cost (ex ante efficient investment, ex post efficient allocation). -/
noncomputable def optInvestmentWelfare {S J : Type} [Fintype S] [Fintype J]
    (ω : InvestmentInstance P S J) : ℝ :=
  sSup (Set.range ω.optNetWelfare)

/-- `x` is a `β`-approximation for investment (in the truthful mechanism `(x, p)`):
`W̄_x(ω) ≥ β W̄*(ω)` for every investment instance `ω` (any finite state space, any prior, any
investor, any finite set of investments). -/
def InvApprox (x : Algorithm P) (p : PaymentRule N O) (β : ℝ) : Prop :=
  ∀ (S J : Type) [Fintype S] [Fintype J] (ω : InvestmentInstance P S J),
    β * optInvestmentWelfare ω ≤ investmentWelfare x p ω

/-- `x` is a `β`-approximation for certain investment: the same inequality for every investment
instance with exactly one state. -/
def CertainInvApprox (x : Algorithm P) (p : PaymentRule N O) (β : ℝ) : Prop :=
  ∀ (S J : Type) [Fintype S] [Fintype J], Fintype.card S = 1 → ∀ (ω : InvestmentInstance P S J),
    β * optInvestmentWelfare ω ≤ investmentWelfare x p ω

end InvestmentGuarantees
