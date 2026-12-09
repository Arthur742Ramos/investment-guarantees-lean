# investment-guarantees-lean

A Lean 4 / Mathlib formalization of the main results of

> Mohammad Akbarpour, Scott Duke Kominers, Kevin Michael Li, Shengwu Li and Paul Milgrom,
> *Algorithmic Mechanism Design With Investment*, Econometrica 91(6) (2023), 1969–2003,
> doi:[10.3982/ECTA19559](https://doi.org/10.3982/ECTA19559)
> ([author PDF](https://web.stanford.edu/~mohamwad/InvestmentIncentives.pdf)).

All mathematics here is the authors'. This repository machine-checks their statements in the model
described below. Every result listed under Coverage is proved with no `sorry`, no `admit` and no
new axioms. The only exceptions are the intentional `sorry` placeholders in the Comparator challenge
file `Challenge.lean`, which is not part of the library.

Lean `v4.36.0`, Mathlib `v4.36.0`, no other dependencies. License: Apache-2.0.
Maintainer and formalization author: Arthur Freitas Ramos. The Lean code was written with
Claude Code (an AI agent); see "Provenance" below.

## Coverage

| Paper | Lean | File |
|---|---|---|
| Lemma 2.2, easy direction (truthful ⇒ weakly monotone) | `Truthful.weaklyMonotone` | `Mechanism.lean` |
| **Lemma 2.2**, both directions, for every problem (weak monotonicity ⇒ some payment rule is truthful) | `weaklyMonotone_iff_exists_truthful`, `truthful_truthfulPayment`; single-bidder core `SinglePlayer.exists_potential` | `Implementability.lean`, `SinglePlayer.lean` |
| Lemma 2.2 for the knapsack problem, with threshold payments | `Knapsack.weaklyMonotone_iff_exists_truthful`, `Knapsack.truthful_thresholdPayment` | `Knapsack/Basic.lean` |
| Lemma 2.3, consequence used by the paper: the investment guarantee, β-bounded confirming externalities and XCONE do not depend on the truthful payment rule (no separate theorem that `BR` is the same) | `invApprox_iff_of_truthful`, `boundedConfirming_iff_of_truthful`, `xcone_iff_of_truthful`, taxation principle `Truthful.payment_eq_of_outcome_eq` | `Main.lean`, `Mechanism.lean` |
| Proposition 2.5 | `allocApprox_of_invApprox` | `Main.lean` |
| **Theorem 2.6** (uncertainty does not change the guarantee) | `invApprox_iff_certainInvApprox` | `Main.lean` |
| Proposition 2.7 | `externality_eq_of_confirms` | `Mechanism.lean` |
| Lemma A.7 (threshold-free form) | `certainInvApprox_iff_pivotalBound` | `Main.lean`, `Pivotal.lean` |
| **Theorem 2.9** | `bounded_of_certainInvApprox` (the proof gives the bound for every change, `externality_bound_of_certain`) | `Main.lean`, `Pivotal.lean` |
| **Theorem 2.10** | `certainInvApprox_of_bounded` | `Main.lean`, `Pivotal.lean` |
| **Corollary 2.11**, as stated (weak monotonicity is the only hypothesis) | `corollary_2_11_of_weaklyMonotone`; for a given truthful mechanism: `corollary_2_11` (`List.TFAE`); knapsack with threshold payments: `Knapsack.corollary_2_11_knapsack` | `Implementability.lean`, `Main.lean`, `Knapsack/Basic.lean` |
| **Theorem 2.13** (XCONE + allocative ⇒ investment) | `invApprox_of_xcone`, `invApprox_iff_allocApprox_of_xcone` | `Main.lean` |
| §1.1 satisficing rule: monotone | `Knapsack.satisficing_weaklyMonotone` | `Knapsack/Satisficing.lean` |
| §1.1: its threshold auction is truthful | `Knapsack.satisficing_truthful` | `Knapsack/Satisficing.lean` |
| §1.1: allocative guarantee ≥ 99% (any number of bidders), exactly 99% (three bidders, tight instance) | `Knapsack.satisficing_allocApprox`, `TableI.satisficing_allocativeGuarantee`, `TableI.tight_instance` | `Knapsack/Satisficing.lean`, `Knapsack/TableI.lean` |
| Table I: investment is the unique best response; selfish net welfare `2ε`, optimum `1 + 2ε`; `A`'s threshold price is `0` | `TableI.tableI_welfare`, `TableI.tableI_thresholdPrice` | `Knapsack/TableI.lean` |
| Table I: ratio `2ε/(1+2ε) → 0` | `TableI.tableI_ratio_tendsto`, `TableI.tableI_ratio_small` | `Knapsack/TableI.lean` |
| §1.1: investment guarantee is `0` (not a β-approximation for any β > 0, in any truthful mechanism) | `TableI.satisficing_not_invApprox`, `TableI.satisficing_investmentGuarantee` | `Knapsack/TableI.lean` |

Names are in the namespace `InvestmentGuarantees` (knapsack results in
`InvestmentGuarantees.Knapsack`, Table I in `InvestmentGuarantees.Knapsack.TableI`).
`Challenge.lean` restates 22 of these results as `akllm_*` theorems for Comparator.
With both `InvestmentGuarantees` and `InvestmentGuarantees.Knapsack` open, the names
`weaklyMonotone_iff_exists_truthful` of the general and the knapsack Lemma 2.2 are ambiguous;
write them qualified.

## Model and semantic restrictions

The definitions are in `InvestmentGuarantees/Basic.lean` and `InvestmentGuarantees/Knapsack/Defs.lean`.

* **Problem** (`Problem N O`, §2.1, Assumption 2.1). `N` (bidders) and `O` (outcomes) are finite
  types. For each bidder `n` and outcome `o`, `V n o` is a nonempty closed order-connected subset of
  `[0, ∞)`, i.e. a closed interval `[a, b]` or `[a, ∞)` with `a ≥ 0`, possibly a single point (as in
  `V n unpacked = {0}`). `feasible` is a family of feasible sets `A ⊆ O^N`. The instances are all
  `(v, A)` with `A ∈ feasible` and `v ∈ ∏ₙ ∏ₒ V n o`, which is the product structure of
  Assumption 2.1. The paper lets `N` and `O` vary inside one problem. Every definition and result
  works with a fixed `N` and `O`: an allocation instance has one feasible set `A`, and an
  investment instance has one `N` and `O` but a feasible set `A(s) ∈ feasible` that may vary with
  the state `s`. So fixing `N` and `O` per problem loses nothing.
* **Algorithm** (`Algorithm P`). A deterministic function with `x v A ∈ A` on every instance.
  Payments are a separate function `p v A n`, paid by `n` to the auctioneer.
* **Weak monotonicity** (inequality (1)), **truthfulness**, **β-approximation for allocation**,
  the **externality** (expression (2), the change in `n`'s payment plus the change in others'
  welfare), **confirming changes** (inequality (3)), **β-bounded confirming externalities**
  (Definition 2.8) and **XCONE** (Definition 2.12) follow the paper's formulas.
* **Investment instances** (§2.4). These have a finite state type `S` with a probability vector
  `g` (nonnegative, summing to 1) and an investor `ι`. The finite investment set is indexed by a
  finite type `J`: investment `j` is a state-dependent value `νι j : S → Vι` and a cost
  `cost j ∈ ℝ`. Some investment must have cost `0` (the status quo). There are also the others'
  values `ν₋ι(s)` and a feasible set `A(s) ∈ feasible`. Indexing by a type allows repeated
  investments, which changes nothing. Negative costs are allowed, as in the paper's footnote 10.
* **Benchmarking.** `BR` is the set of investments that maximize the investor's expected utility
  `∑ₛ g(s)[νι(s)·xι − pι] − c` in the mechanism `(x, p)`. `W̄_x(ω)` is the **minimum**, over `BR`,
  of the expected welfare net of cost. `W̄*(ω)` is the **maximum**, over all investments, of the
  expected ex post optimal welfare net of cost. `InvApprox x p β` requires `β W̄*(ω) ≤ W̄_x(ω)` for
  every instance, whoever invests and for every finite state space (any `S : Type`).
  `CertainInvApprox` is the same condition restricted to `Fintype.card S = 1`.

### The payment rule

The paper defines `BR` (and hence the investment guarantee) through "some truthful mechanism
`(x, p)`". It then drops `p`, relying on Lemma 2.3 (prices are threshold prices plus a term that
does not depend on the bidder's report). Here `p` is an explicit argument.

* The theorems of Section 2.4 in `Main.lean` assume `WeaklyMonotone x` and a payment rule `p`
  with `Truthful x p`. They conclude the statement for the mechanism `(x, p)`.
* The result does not depend on which truthful `p` is used (`invApprox_iff_of_truthful`), so
  "the" investment guarantee of `x` is well defined. The same holds for β-bounded confirming
  externalities and XCONE (`boundedConfirming_iff_of_truthful`, `xcone_iff_of_truthful`). There is
  no separate theorem that `BR` is the same for every truthful `p`.
* **Lemma 2.2 is proved in both directions for every problem** (`weaklyMonotone_iff_exists_truthful`).
  `truthfulPayment x` is an explicit payment rule, and `truthful_truthfulPayment` shows that it
  makes every weakly monotone `x` truthful. The value sets may be bounded or unbounded intervals
  and may be single points. Ties are broken arbitrarily, and outcomes a bidder never receives
  need no special treatment.

#### Corollary 2.11 as stated in the paper

The paper's statement is "for any weakly monotone algorithm `x` and any `β ∈ [0, 1]`, the
following are equivalent: (1) `x` is a β-approximation for investment, (2) `x` is a
β-approximation for certain investment, (3) `x` has β-bounded confirming externalities". (1) and
(3) are defined relative to "some truthful mechanism `(x, p)`". The Lean statement
`corollary_2_11_of_weaklyMonotone` (Comparator: `akllm_corollary_2_11_weaklyMonotone`) is:

```lean
theorem corollary_2_11_of_weaklyMonotone {x : Algorithm P} (hW : WeaklyMonotone x) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (∃ p : PaymentRule N O, Truthful x p) ∧ ∀ p : PaymentRule N O, Truthful x p →
      [InvApprox x p β, CertainInvApprox x p β, BoundedConfirmingExternalities x p β].TFAE
```

* The only hypothesis on `x` is weak monotonicity, as in the paper.
* The first conjunct is Lemma 2.2: "some truthful mechanism `(x, p)`" exists, so the notions in
  (1)–(3) are not vacuous.
* The second conjunct proves the equivalence for **every** truthful `p`. This covers whichever
  truthful mechanism the reader fixes. Together with `invApprox_iff_of_truthful`, it is the
  paper's statement with `p` suppressed.
* `Problem`, `Algorithm`, `WeaklyMonotone`, `Truthful`, `InvApprox`, `CertainInvApprox` and
  `BoundedConfirmingExternalities` are the definitions described above. Comparator compares them
  with the Challenge copies, value included.

#### How the existence direction is proved

The paper cites Lemma 2.2 from Lavi, Mu'alem and Nisan (2003) and Saks and Yu (2005). Footnote 5
notes that sufficiency holds because `Vₙ` is convex. Saks and Yu prove it for every convex domain
using closures of the outcome regions, straight paths and a minimal-perimeter triangle. The
Lean proof uses a shorter route that exploits the product structure `Vₙ = ∏ₒ Vₙₒ`. It is not
taken from either paper. It is in `SinglePlayer.lean`, for one bidder `n` with `v₋ₙ` and `A`
fixed, and the choice function `f(w) = xₙ(w, v₋ₙ, A)`.

1. *Lines.* Moving only coordinate `o`, weak monotonicity makes `{r : f selects o}` an upper set.
   Its infimum is a threshold. If `f` selects `o` somewhere on the line,
   `F(r) = max(r − threshold, 0)`, the integral of `[f = o]` along the line; otherwise `F = 0`.
   No measure theory is needed.
2. *Rectangles.* Moving coordinate `a` then `b` changes `F` by the same total as moving `b` then
   `a` (`rect_J`). Inside the rectangle, a point where `f` selects neither `a` nor `b` lies weakly
   left of every point selecting `a` and weakly below every point selecting `b`, and points
   selecting `a` have weakly larger `vₐ − v_b` than points selecting `b`. These three facts are
   instances of weak monotonicity. From them `rect_ineq` gives one inequality between the four
   thresholds on the sides of the rectangle; `rect_sorted` applies it twice, the second time with
   the coordinates swapped, to get the identity.
3. *Potential.* `Uₙ(w)` moves each coordinate once from a base point in `Vₙ`. By step 2,
   changing any single coordinate of `w` changes `Uₙ` by exactly the line integral
   (`potential_move`).
4. *Truthfulness.* `Uₙ(u) + (w − u)·e_{f(u)} ≤ Uₙ(w)` for all `u, w ∈ Vₙ`
   (`potential_subgrad`), by induction on the number of coordinates where `u` and `w` differ.
   Bidder `n` pays `vₙ·xₙ(v, A) − Uₙ(vₙ)`. The inequality is exactly truthfulness.

Closedness of the intervals is not used. Lower bounds are needed only to define the thresholds,
and they hold because values are nonnegative.
* The paper's footnote 6 sets aside infinite thresholds. The proofs here never need the threshold
  vector to be finite: the zero-utility type is the lowest point of `Vₙ`, and a threshold vector is
  built only inside the proof of Theorem 2.10. So no finiteness assumption is added.

### Section 1.1 and Table I

* **Knapsack problem** (`Knapsack.problem N`). Outcome `true` means packed. `V n true = [0, ∞)` and
  `V n false = {0}`. The feasible sets are `{a | ∑_{packed} q n ≤ Q}` with sizes `0 < q n ≤ Q`
  (positive sizes, each item fits on its own, §1.1 and footnote 15) and `Q ≥ 0`.
* **Satisficing rule.** If the most valuable item has at least 99% of the total value, pack only
  that item; otherwise optimize exactly. The source does not fix tie-breaking. The rule is
  therefore parametrized by an arbitrary `TieBreaking` (a choice of most valuable item, and a
  choice of optimal packing), and **every result holds for every tie-breaking rule**. Tie-breaking
  rules exist (`TieBreaking.nonempty`).
* **Threshold payments** (`thresholdPayment`). This is `τₙ(v₋ₙ, A, x)·xₙ(v, A)`, the infimum of
  `wₒ` over the `w ∈ Vₙ` that receive the current outcome `o`. Because this set contains `vₙₒ`, the
  paper's cap at `sup Vₙₒ` never binds for the charged outcome.
* **Table I** uses three bidders, capacity `1`, sizes `0.4, 0.6, 0.5` and values `ε, 1, 0.5`.
  Bidder `A` can invest `200` to raise its value to `200 + 2ε`. The paper only says `ε > 0`.
  `ε < 148.5` is the cutoff for the satisficing rule to pack `A` and `B` before the investment and
  only `A` after it; it is not a bound taken from the welfare figures. The formal statements take
  `0 < ε ≤ 1`, which suffices because the paper's point is the limit `ε → 0`. The conclusions
  hold for **every** payment rule making the algorithm truthful, not only the threshold rule. Bidder `A` is packed with and without the investment, so by the taxation
  principle it pays the same price either way.
* **"Guarantee" as "the largest β"** is stated with `IsGreatest` over `β ∈ [0, 1]`: `99/100` for
  allocation and `0` for investment. The exact-99% statement and the zero-investment statement are
  for the three-bidder problem of Table I. The `≥ 99%` bound holds for every finite set of bidders.

### Proof notes

The proofs follow the paper. Two Lean-specific choices are worth flagging.

* Theorem 2.6 and Lemma A.7 are proved through `PivotalBound`. This is the paper's β-pivotality,
  with the threshold type replaced by the lowest point of `Vₙ` and normalized utility `uₙ(w)`. It
  is equivalent to β-approximation for certain investment.
* Theorem 2.10 uses the paper's convex combination `ε·vₙ + (1 − ε)·τₙ` and a limit `ε → 0`. Here
  `τₙ` is built from the price menu of the truthful mechanism. For outcomes `n` never receives, it
  is set to a finite value large enough for the argument.

## Not formalized

Theorem 2.4 (zero externalities ⇔ maximal-in-range), Propositions 2.15–2.18 (non-bossiness and
combinations), Proposition 2.21 (multiple investors) and Section 3 (greedy and FPTAS
algorithms).

## Layout and checks

* `InvestmentGuarantees/` is the library (`import InvestmentGuarantees`).
* `InvestmentGuaranteesTest/` holds the public API tests and the axiom audit (`#guard_msgs` on
  `#print axioms` for every public theorem).
* `Challenge.lean` and `Solution.lean` form the Comparator package. Both are generated by
  `scripts/make_challenge.py` from the library and `scripts/statements.lean.in`. The Challenge
  imports only Mathlib and restates the statement-bearing definitions verbatim.
  `comparator.json` has no definition holes, so every definition is compared value included.
  Only `propext`, `Quot.sound` and `Classical.choice` are permitted.
* `scripts/check_no_sorry.sh` checks the library, tests and Solution for `sorry`, `admit` and
  `axiom`.

```
lake exe cache get
lake build && lake test
lake build InvestmentGuarantees Solution && lake comparator   # needs bubblewrap
```

CI (`.github/workflows/ci.yml`) runs the build, the tests, the no-sorry check, the Challenge
regeneration check and `lake comparator`. `.github/workflows/palomar-preflight.yml` runs the full
mechanical verification job of the pinned PalomarSubmission pipeline as an advisory preflight. It
does not submit or register anything.

## Provenance

The Lean code, tests, packaging and this README were written by an AI agent (Claude Code, by
Anthropic) at the direction of the maintainer, Arthur Freitas Ramos. Correctness rests on the
Lean kernel and on `lake comparator`. No independent human expert has reviewed statement
fidelity, and the paper's authors have not been consulted.
