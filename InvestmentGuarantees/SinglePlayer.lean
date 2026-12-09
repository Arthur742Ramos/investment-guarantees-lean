/-
Copyright (c) 2026 Arthur Freitas Ramos. Released under the Apache 2.0 license.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Tactic.Linarith

/-!
# Weak monotonicity suffices on a product of intervals (single bidder)

This file proves the existence direction of Lemma 2.2 of Akbarpour, Kominers, Li, Li and
Milgrom for one bidder, whose value vectors `w : O → ℝ` range over a product
`Box I = ∏ₒ I o` of nonempty, order-connected, bounded-below sets of reals. This covers the
problems of `InvestmentGuarantees.Problem` (each `I o` is a closed interval `[a, b]` or `[a, ∞)`,
possibly a single point); closedness is not needed.

The source paper cites the result from Saks and Yu (2005) and Lavi, Mu'alem and Nisan (2003).
Saks and Yu prove it for every convex domain, using closures of the outcome regions, straight
paths and a minimal-perimeter triangle. For a product of intervals there is a more elementary
route, used here; it is not taken from either paper.

* **One coordinate at a time.** Fix a point `x` and an outcome `o`. Along the line that moves
  coordinate `o` of `x`, weak monotonicity says that the set of values at which `f` selects `o`
  is an upper set (`upset`). Its infimum is the threshold `thr`, and `F x o r = (r - thr)⁺` is
  the integral of `[f = o]` along the line. `J x o s` is the increment of `F` from `x o` to `s`.
* **Rectangles commute** (`rect_J`). Moving coordinate `a` then `b` gives the same total
  increment as moving `b` then `a`. In the rectangle spanned by the two moves the outcomes split
  into three classes (`a`, `b`, any other outcome), and weak monotonicity between pairs of points
  gives three separation properties. `rect_ineq` turns them into an identity between the four
  thresholds on the sides of the rectangle; it is the only two-dimensional step.
* **The potential** (`potential`). Starting from a base point, move every coordinate once in a
  fixed order (`stair`). Commuting rectangles show that moving any single coordinate of `x`
  changes the potential by exactly `J` (`potential_move`).
* **Subgradient inequality** (`potential_subgrad`). `U u + (w (f u) - u (f u)) ≤ U w` for all
  `u, w` in the box, by induction on the number of coordinates where `u` and `w` differ. This is
  truthfulness of the payment `w (f w) - U w` (`exists_potential`).

Ties are arbitrary throughout: nothing assumes how `f` breaks them. Outcomes that are never
selected have threshold `+∞` (empty line sets) and contribute nothing. Unbounded intervals and
single points need no special treatment.
-/

open Function Finset

@[expose] public section

namespace InvestmentGuarantees.SinglePlayer


/-- The two-dimensional core. Points `(p, q)` of the rectangle `[p0, p1] × [q0, q1]` are of
class `A` (the first coordinate's outcome is selected), `B` (the second's) or neither. The
separation properties `h3`–`h5` are what weak monotonicity gives for pairs of points: a point of
neither class lies weakly left of every `A` point and weakly below every `B` point, and `A`
points have a larger `p - q` than `B` points. `α0` and `α1` are the thresholds of `A` on the
bottom and top sides (only the properties used are assumed), `β0` and `β1` those of `B` on the
left and right sides. Then `α1 - α0 ≤ β1 - β0`; applied to the transposed rectangle it gives
equality, which is the rectangle identity `rect_J`. -/
theorem rect_ineq {A B : ℝ → ℝ → Prop} {p0 p1 q0 q1 α0 α1 β0 β1 : ℝ}
    (h3 : ∀ p q p' q', p0 ≤ p → p ≤ p1 → q0 ≤ q → q ≤ q1 → p0 ≤ p' → p' ≤ p1 → q0 ≤ q' →
      q' ≤ q1 → A p q → ¬ A p' q' → ¬ B p' q' → p' ≤ p)
    (h4 : ∀ p q p' q', p0 ≤ p → p ≤ p1 → q0 ≤ q → q ≤ q1 → p0 ≤ p' → p' ≤ p1 → q0 ≤ q' →
      q' ≤ q1 → B p q → ¬ A p' q' → ¬ B p' q' → q' ≤ q)
    (h5 : ∀ p q p' q', p0 ≤ p → p ≤ p1 → q0 ≤ q → q ≤ q1 → p0 ≤ p' → p' ≤ p1 → q0 ≤ q' →
      q' ≤ q1 → A p q → B p' q' → p' - q' ≤ p - q)
    (hα0 : p0 ≤ α0 ∧ α0 ≤ p1) (hα0A : ∀ r, α0 < r → r ≤ p1 → A r q0)
    (hα1 : p0 ≤ α1 ∧ α1 ≤ p1) (hα1A : ∀ r, p0 ≤ r → r < α1 → ¬ A r q1)
    (hβ0 : q0 ≤ β0 ∧ β0 ≤ q1) (hβ0B : ∀ y, q0 ≤ y → y < β0 → ¬ B p0 y)
    (hβ1 : q0 ≤ β1 ∧ β1 ≤ q1) (hβ1B : ∀ y, β1 < y → y ≤ q1 → B p1 y) :
    α1 - α0 ≤ β1 - β0 := by
  obtain ⟨hα0l, hα0u⟩ := hα0
  obtain ⟨hα1l, hα1u⟩ := hα1
  obtain ⟨hβ0l, hβ0u⟩ := hβ0
  obtain ⟨hβ1l, hβ1u⟩ := hβ1
  -- Step 0: `β0 ≤ β1`.
  have hββ : β0 ≤ β1 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨y, h_y⟩ : ∃ z : ℝ, z = (β1 + β0) / 2 := ⟨_, rfl⟩
    obtain ⟨y', h_yp⟩ : ∃ z : ℝ, z = (y + β0) / 2 := ⟨_, rfl⟩
    have hBy : B p1 y := hβ1B y (by linarith) (by linarith)
    have hnB : ¬ B p0 y' := hβ0B y' (by linarith)
      (by linarith)
    have hnA : ¬ A p0 y' := by
      intro hA
      have := h5 p0 y' p1 y le_rfl (by linarith) (by linarith)
        (by linarith) (by linarith) le_rfl (by linarith)
        (by linarith) hA hBy
      linarith
    have := h4 p1 y p0 y' (by linarith) le_rfl (by linarith)
      (by linarith) le_rfl (by linarith) (by linarith)
      (by linarith) hBy hnA hnB
    linarith
  rcases le_or_gt α1 α0 with hαα | hαα
  · linarith
  -- From now on `α0 < α1`.
  -- (a) the top row is `B` strictly between `α0` and `α1`.
  have hTopB : ∀ r, α0 < r → r < α1 → B r q1 := by
    intro r hr1 hr2
    by_contra hnB
    have hnA := hα1A r (by linarith) hr2
    have hA := hα0A ((α0 + r) / 2) (by linarith) (by linarith)
    have := h3 ((α0 + r) / 2) q0 r q1 (by linarith) (by linarith) le_rfl (by linarith)
      (by linarith) (by linarith) (by linarith) le_rfl hA hnA hnB
    linarith
  -- (b) `α1 - α0 ≤ q1 - q0`.
  have hb : α1 - α0 ≤ q1 - q0 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨ε, h_ε⟩ : ∃ z : ℝ, z = (α1 - α0 - (q1 - q0)) / 4 := ⟨_, rfl⟩
    have hε : 0 < ε := by linarith
    have hB := hTopB (α1 - ε) (by linarith) (by linarith)
    have hA := hα0A (α0 + ε) (by linarith) (by linarith)
    have := h5 (α0 + ε) q0 (α1 - ε) q1 (by linarith) (by linarith) le_rfl (by linarith)
      (by linarith) (by linarith) (by linarith) le_rfl hA hB
    linarith
  -- (c) the key lemma: a `B` point `(rQ, yQ)` forces `B` on the left side above
  -- `yQ - rQ + α0`.
  have hL : ∀ rQ yQ, p0 ≤ rQ → rQ ≤ p1 → q0 ≤ yQ → yQ ≤ q1 → B rQ yQ →
      β0 ≤ max q0 (yQ - rQ + α0) := by
    intro rQ yQ hr0 hr1 hy0 hy1 hBQ
    by_contra hlt
    push Not at hlt
    obtain ⟨m, h_m⟩ : ∃ z : ℝ, z = max q0 (yQ - rQ + α0) := ⟨_, rfl⟩
    have hm0 : q0 ≤ m := by rw [h_m]; exact le_max_left _ _
    have hm1 : yQ - rQ + α0 ≤ m := by rw [h_m]; exact le_max_right _ _
    obtain ⟨y', h_yp⟩ : ∃ z : ℝ, z = (m + β0) / 2 := ⟨_, rfl⟩
    have hy'1 : m < y' := by linarith
    have hy'2 : y' < β0 := by linarith
    have hnB : ¬ B p0 y' := hβ0B y' (by linarith) hy'2
    have hnA : ¬ A p0 y' := by
      intro hA
      have := h5 p0 y' rQ yQ le_rfl (by linarith) (by linarith) (by linarith) hr0 hr1 hy0 hy1
        hA hBQ
      linarith
    obtain ⟨y'', h_ypp⟩ : ∃ z : ℝ, z = (m + y') / 2 := ⟨_, rfl⟩
    have hy''1 : m < y'' := by linarith
    have hy''2 : y'' < y' := by linarith
    obtain ⟨c, h_c⟩ : ∃ z : ℝ, z = min p1 (y'' - yQ + rQ) := ⟨_, rfl⟩
    have hc : α0 < c := by rw [h_c]; exact lt_min (by linarith) (by linarith)
    obtain ⟨r, h_r⟩ : ∃ z : ℝ, z = (α0 + c) / 2 := ⟨_, rfl⟩
    have hr1' : α0 < r := by linarith
    have hr2' : r < c := by linarith
    have hcp : c ≤ p1 := by rw [h_c]; exact min_le_left _ _
    have hcy : c ≤ y'' - yQ + rQ := by rw [h_c]; exact min_le_right _ _
    have hAr : A r y'' := by
      by_contra hnAr
      by_cases hBr : B r y''
      · have := h4 r y'' p0 y' (by linarith) (by linarith) (by linarith) (by linarith) le_rfl
          (by linarith) (by linarith) (by linarith) hBr hnA hnB
        linarith
      · have hA0 := hα0A ((α0 + r) / 2) (by linarith) (by linarith)
        have := h3 ((α0 + r) / 2) q0 r y'' (by linarith) (by linarith) le_rfl (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) hA0 hnAr hBr
        linarith
    have := h5 r y'' rQ yQ (by linarith) (by linarith) (by linarith) (by linarith) hr0 hr1
      hy0 hy1 hAr hBQ
    linarith
  -- (d) `β0 ≤ q1 - (α1 - α0)`.
  have hd : β0 ≤ q1 - (α1 - α0) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨ε, h_ε⟩ : ∃ z : ℝ, z = (β0 - (q1 - (α1 - α0))) / 2 := ⟨_, rfl⟩
    have hε : 0 < ε := by linarith
    obtain ⟨r, h_r⟩ : ∃ z : ℝ, z = max ((α0 + α1) / 2) (α1 - ε) := ⟨_, rfl⟩
    have hr1 : α0 < r := by rw [h_r]; exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hr2 : r < α1 := by rw [h_r]; exact max_lt (by linarith) (by linarith)
    have hr3 : α1 - ε ≤ r := by rw [h_r]; exact le_max_right _ _
    have := hL r q1 (by linarith) (by linarith) (by linarith) le_rfl (hTopB r hr1 hr2)
    rcases le_total q0 (q1 - r + α0) with h | h
    · rw [max_eq_right h] at this; linarith
    · rw [max_eq_left h] at this; linarith
  -- (e) conclusion.
  rcases eq_or_lt_of_le hβ1u with hβq | hβq
  · rw [hβq]; linarith
  · -- `B` on the right side above `β1`.
    have hii : ∀ y, β1 < y → y ≤ q1 → p1 - α0 + q0 ≤ y := by
      intro y hy1 hy2
      by_contra hlt
      push Not at hlt
      obtain ⟨r, h_r⟩ : ∃ z : ℝ, z = (α0 + min p1 (p1 + q0 - y)) / 2 := ⟨_, rfl⟩
      have hmin : α0 < min p1 (p1 + q0 - y) := lt_min (by linarith) (by linarith)
      have hr1 : α0 < r := by linarith
      have hr2 : r < min p1 (p1 + q0 - y) := by linarith
      have hr3 := lt_of_lt_of_le hr2 (min_le_left _ _)
      have hr4 := lt_of_lt_of_le hr2 (min_le_right _ _)
      have := h5 r q0 p1 y (by linarith) hr3.le le_rfl (by linarith) (by linarith) le_rfl
        (by linarith) hy2 (hα0A r hr1 hr3.le) (hβ1B y hy1 hy2)
      linarith
    have hfin : β0 ≤ β1 - (p1 - α0) := by
      by_contra hlt
      push Not at hlt
      obtain ⟨y, h_y⟩ : ∃ z : ℝ, z = min q1 ((β1 + (β0 + (p1 - α0))) / 2) := ⟨_, rfl⟩
      have hy1 : β1 < y := by rw [h_y]; exact lt_min hβq (by linarith)
      have hy2 : y ≤ q1 := by rw [h_y]; exact min_le_left _ _
      have hy3 : y ≤ (β1 + (β0 + (p1 - α0))) / 2 := by rw [h_y]; exact min_le_right _ _
      have := hL p1 y (by linarith) le_rfl (by linarith) hy2 (hβ1B y hy1 hy2)
      have hq := hii y hy1 hy2
      rw [max_eq_right (by linarith)] at this
      linarith
    linarith


variable {O : Type} [DecidableEq O] (I : O → Set ℝ) (f : (O → ℝ) → O)

/-- The product `∏ₒ I o` of the coordinate sets: the bidder's possible value vectors. -/
def Box : Set (O → ℝ) := {w | ∀ o, w o ∈ I o}

/-- Weak monotonicity of a single-bidder choice function `f` on the box (inequality (1) of the
paper): `[w - u] · [f(w) - f(u)] ≥ 0`. -/
def WMon : Prop := ∀ u ∈ Box I, ∀ w ∈ Box I, w (f u) - u (f u) ≤ w (f w) - u (f w)

/-- The values of coordinate `o` (with the other coordinates of `x` fixed) at which `f` selects
`o`. -/
def lineSet (x : O → ℝ) (o : O) : Set ℝ := {r | r ∈ I o ∧ f (update x o r) = o}

/-- The threshold of `o` on the line through `x` in direction `o`. -/
noncomputable def thr (x : O → ℝ) (o : O) : ℝ := sInf (lineSet I f x o)

open Classical in
/-- `F x o r = (r - thr)⁺`, the integral of `[f = o]` along the line through `x` in direction
`o` (`0` if `f` never selects `o` on that line). -/
noncomputable def F (x : O → ℝ) (o : O) (r : ℝ) : ℝ :=
  if (lineSet I f x o).Nonempty then max (r - thr I f x o) 0 else 0

/-- The increment of `F` when coordinate `o` moves from `x o` to `s`. -/
noncomputable def J (x : O → ℝ) (o : O) (s : ℝ) : ℝ := F I f x o s - F I f x o (x o)

variable {I f}

lemma update_mem_box {x : O → ℝ} (hx : x ∈ Box I) {o : O} {r : ℝ} (hr : r ∈ I o) :
    update x o r ∈ Box I := by
  intro o'
  by_cases h : o' = o
  · subst h; simpa using hr
  · simpa [update_of_ne h] using hx o'

lemma lineSet_update (x : O → ℝ) (o : O) (r : ℝ) :
    lineSet I f (update x o r) o = lineSet I f x o := by
  simp [lineSet, update_idem]

lemma F_update (x : O → ℝ) (o : O) (r : ℝ) : F I f (update x o r) o = F I f x o := by
  funext s
  unfold F thr
  rw [lineSet_update]


/-- The set of values of coordinate `o` at which `f` selects `o` is an upper set. -/
lemma upset (hW : WMon I f) {x : O → ℝ} (hx : x ∈ Box I) {o : O} {r r' : ℝ}
    (hr : r ∈ lineSet I f x o)
    (hrr : r ≤ r') (hr' : r' ∈ I o) : r' ∈ lineSet I f x o := by
  refine ⟨hr', ?_⟩
  by_contra hne
  have hu := update_mem_box hx hr.1
  have hw := update_mem_box hx hr'
  have h := hW _ hu _ hw
  rw [hr.2] at h
  simp only [update_self] at h
  rw [update_of_ne hne, update_of_ne hne] at h
  have : r' = r := by linarith
  subst this
  exact hne hr.2

lemma lineSet_bdd (hb : ∀ o, BddBelow (I o)) (x : O → ℝ) (o : O) : BddBelow (lineSet I f x o) :=
  (hb o).mono fun _ h => h.1

lemma mem_of_thr_lt (hW : WMon I f) {x : O → ℝ} (hx : x ∈ Box I) {o : O}
    (hne : (lineSet I f x o).Nonempty) {r : ℝ} (hr : r ∈ I o) (hlt : thr I f x o < r) :
    r ∈ lineSet I f x o := by
  obtain ⟨s, hs, hsr⟩ := exists_lt_of_csInf_lt hne hlt
  exact upset hW hx hs hsr.le hr

lemma not_mem_of_lt_thr (hb : ∀ o, BddBelow (I o)) {x : O → ℝ} {o : O} {r : ℝ}
    (hlt : r < thr I f x o) : r ∉ lineSet I f x o := fun h =>
  absurd (csInf_le (lineSet_bdd hb x o) h) (not_le.2 hlt)

/-- On a segment `[p0, p1]` of a line in direction `o`, the set where `f` selects `o` is an
interval `(α, p1]` up to its endpoint, and the increment of `F` is its length. -/
lemma exists_threshold (hW : WMon I f) (hI : ∀ o, (I o).OrdConnected)
    (hb : ∀ o, BddBelow (I o)) {x : O → ℝ} (hx : x ∈ Box I) {o : O} {p0 p1 : ℝ} (h0 : p0 ∈ I o)
    (h1 : p1 ∈ I o) (hp : p0 ≤ p1) :
    ∃ α, (p0 ≤ α ∧ α ≤ p1) ∧ F I f x o p1 - F I f x o p0 = p1 - α ∧
      (∀ r, α < r → r ≤ p1 → f (update x o r) = o) ∧
      (∀ r, p0 ≤ r → r < α → f (update x o r) ≠ o) := by
  have hmem : ∀ r, p0 ≤ r → r ≤ p1 → r ∈ I o := fun r h0' h1' => (hI o).out h0 h1 ⟨h0', h1'⟩
  by_cases hne : (lineSet I f x o).Nonempty
  · set θ := thr I f x o
    refine ⟨max p0 (min p1 θ), ⟨le_max_left _ _, max_le hp (min_le_left _ _)⟩, ?_, ?_, ?_⟩
    · unfold F
      rw [ite_eq_left hne, ite_eq_left hne]
      rcases le_total θ p0 with h | h
      · rw [min_eq_right (h.trans hp), max_eq_left h, max_eq_left (by linarith),
          max_eq_left (by linarith)]
        ring
      · rcases le_total θ p1 with h' | h'
        · rw [min_eq_right h', max_eq_right h, max_eq_left (by linarith),
            max_eq_right (by linarith)]
          ring
        · rw [min_eq_left h', max_eq_right hp, max_eq_right (by linarith),
            max_eq_right (by linarith)]
          ring
    · intro r hr1 hr2
      have : θ < r := by
        by_contra hle
        push Not at hle
        have : r ≤ min p1 θ := le_min hr2 hle
        have := le_max_right p0 (min p1 θ)
        linarith
      exact (mem_of_thr_lt hW hx hne (hmem r (by linarith [le_max_left p0 (min p1 θ)]) hr2)
        this).2
    · intro r hr1 hr2 hfo
      have hlt : r < θ := by
        have : r < min p1 θ := by
          rcases lt_max_iff.1 hr2 with h | h
          · linarith
          · exact h
        exact lt_of_lt_of_le this (min_le_right _ _)
      exact not_mem_of_lt_thr hb hlt
        ⟨hmem r hr1 (by linarith [min_le_left p1 θ, max_le hp (min_le_left p1 θ)]), hfo⟩
  · refine ⟨p1, ⟨hp, le_rfl⟩, by simp [F, ite_eq_right hne], fun r h1 h2 => absurd h2 (not_le.2 h1),
      fun r hr1 hr2 hfo => hne ⟨r, hmem r hr1 hr2.le, hfo⟩⟩

lemma F_mono (x : O → ℝ) (o : O) {r r' : ℝ} (h : r ≤ r') : F I f x o r ≤ F I f x o r' := by
  unfold F; split_ifs
  · exact max_le_max (by linarith) le_rfl
  · exact le_rfl

lemma F_lip (x : O → ℝ) (o : O) {r r' : ℝ} (h : r ≤ r') :
    F I f x o r' - F I f x o r ≤ r' - r := by
  unfold F; split_ifs
  · rcases le_total (r - thr I f x o) 0 with h1 | h1 <;>
      rcases le_total (r' - thr I f x o) 0 with h2 | h2 <;>
      simp only [max_eq_left, max_eq_right, h1, h2] <;> linarith
  · linarith

lemma F_slope (hb : ∀ o, BddBelow (I o)) {x : O → ℝ} {o : O} {r r' : ℝ}
    (hr : r ∈ lineSet I f x o) (h : r ≤ r') :
    F I f x o r' - F I f x o r = r' - r := by
  have hθ : thr I f x o ≤ r := csInf_le (lineSet_bdd hb x o) hr
  have hne : (lineSet I f x o).Nonempty := ⟨r, hr⟩
  unfold F
  rw [ite_eq_left hne, ite_eq_left hne]
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- If `f` never selects `o` strictly between `c` and `d` on the line, then `F` vanishes up
to `d`. -/
lemma F_eq_zero (hW : WMon I f) {x : O → ℝ} (hx : x ∈ Box I) {o : O} {c d : ℝ} (hc : c ∈ I o)
    (hd : d ∈ I o) (hcd : c < d) (hI' : (I o).OrdConnected)
    (h : ∀ r, c < r → r < d → f (update x o r) ≠ o) {r : ℝ} (hr : r ≤ d) : F I f x o r = 0 := by
  unfold F
  split_ifs with hne
  · have hθ : d ≤ thr I f x o := by
      refine le_csInf hne fun s hs => ?_
      by_contra hlt
      push Not at hlt
      set m := (max s c + d) / 2
      have hm1 : max s c < m := by simp only [m]; linarith [max_lt hlt hcd]
      have hm2 : m < d := by simp only [m]; linarith [max_lt hlt hcd]
      have hmI : m ∈ I o := hI'.out hc hd ⟨by linarith [le_max_right s c], hm2.le⟩
      have := upset hW hx hs (by linarith [le_max_left s c]) hmI
      exact h m (by linarith [le_max_right s c]) hm2 this.2
    exact max_eq_right (by linarith)
  · rfl


/-! ### The rectangle identity -/

lemma rect_wmon (hW : WMon I f) {y : O → ℝ} (hy : y ∈ Box I) {a b : O} (hab : a ≠ b)
    {p q p' q' : ℝ} (hp : p ∈ I a) (hq : q ∈ I b) (hp' : p' ∈ I a) (hq' : q' ∈ I b) :
    (f (update (update y a p) b q) = a → f (update (update y a p') b q') ≠ a →
        f (update (update y a p') b q') ≠ b → p' ≤ p) ∧
    (f (update (update y a p) b q) = b → f (update (update y a p') b q') ≠ a →
        f (update (update y a p') b q') ≠ b → q' ≤ q) ∧
    (f (update (update y a p) b q) = a → f (update (update y a p') b q') = b →
        p' - q' ≤ p - q) := by
  have hu := update_mem_box (update_mem_box hy hp') hq'
  have hw := update_mem_box (update_mem_box hy hp) hq
  have h := hW _ hu _ hw
  have ev : ∀ c, c ≠ a → c ≠ b → ∀ p q, update (update y a p) b q c = y c := by
    intro c hca hcb p q; rw [update_of_ne hcb, update_of_ne hca]
  have eva : ∀ p q, update (update y a p) b q a = p := by
    intro p q; rw [update_of_ne hab, update_self]
  have evb : ∀ p q, update (update y a p) b q b = q := by intro p q; rw [update_self]
  refine ⟨fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 => ?_⟩
  · rw [h1, ev _ h2 h3, ev _ h2 h3, eva, eva] at h; linarith
  · rw [h1, ev _ h2 h3, ev _ h2 h3, evb, evb] at h; linarith
  · rw [h1, h2, eva, eva, evb, evb] at h; linarith

lemma rect_sorted (hW : WMon I f) (hI : ∀ o, (I o).OrdConnected) (hb : ∀ o, BddBelow (I o))
    {y : O → ℝ} (hy : y ∈ Box I) {a b : O} (hab : a ≠ b) {p0 p1 q0 q1 : ℝ}
    (hp0 : p0 ∈ I a) (hp1 : p1 ∈ I a) (hq0 : q0 ∈ I b) (hq1 : q1 ∈ I b) (hp : p0 ≤ p1)
    (hq : q0 ≤ q1) :
    (F I f (update y b q0) a p1 - F I f (update y b q0) a p0) +
        (F I f (update y a p1) b q1 - F I f (update y a p1) b q0) =
      (F I f (update y a p0) b q1 - F I f (update y a p0) b q0) +
        (F I f (update y b q1) a p1 - F I f (update y b q1) a p0) := by
  have mA : ∀ p, p0 ≤ p → p ≤ p1 → p ∈ I a := fun p h1 h2 => (hI a).out hp0 hp1 ⟨h1, h2⟩
  have mB : ∀ q, q0 ≤ q → q ≤ q1 → q ∈ I b := fun q h1 h2 => (hI b).out hq0 hq1 ⟨h1, h2⟩
  have comm : ∀ p q, update (update y b q) a p = update (update y a p) b q := fun p q =>
    (update_comm hab p q y).symm
  obtain ⟨α0, hα0, hFα0, hα0up, hα0dn⟩ :=
    exists_threshold hW hI hb (update_mem_box hy hq0) hp0 hp1 hp
  obtain ⟨α1, hα1, hFα1, hα1up, hα1dn⟩ :=
    exists_threshold hW hI hb (update_mem_box hy hq1) hp0 hp1 hp
  obtain ⟨β0, hβ0, hFβ0, hβ0up, hβ0dn⟩ :=
    exists_threshold hW hI hb (update_mem_box hy hp0) hq0 hq1 hq
  obtain ⟨β1, hβ1, hFβ1, hβ1up, hβ1dn⟩ :=
    exists_threshold hW hI hb (update_mem_box hy hp1) hq0 hq1 hq
  simp only [comm] at hα0up hα0dn hα1up hα1dn
  have W := fun p q p' q' (h1 : p0 ≤ p) (h2 : p ≤ p1) (h3 : q0 ≤ q) (h4 : q ≤ q1)
    (h5 : p0 ≤ p') (h6 : p' ≤ p1) (h7 : q0 ≤ q') (h8 : q' ≤ q1) =>
    rect_wmon hW hy hab (mA p h1 h2) (mB q h3 h4) (mA p' h5 h6) (mB q' h7 h8)
  have i1 : α1 - α0 ≤ β1 - β0 :=
    rect_ineq (A := fun p q => f (update (update y a p) b q) = a)
      (B := fun p q => f (update (update y a p) b q) = b)
      (fun p q p' q' h1 h2 h3 h4 h5 h6 h7 h8 => (W p q p' q' h1 h2 h3 h4 h5 h6 h7 h8).1)
      (fun p q p' q' h1 h2 h3 h4 h5 h6 h7 h8 => (W p q p' q' h1 h2 h3 h4 h5 h6 h7 h8).2.1)
      (fun p q p' q' h1 h2 h3 h4 h5 h6 h7 h8 => (W p q p' q' h1 h2 h3 h4 h5 h6 h7 h8).2.2)
      hα0 hα0up hα1 hα1dn hβ0 (fun q h1 h2 => hβ0dn q h1 h2) hβ1 hβ1up
  have i2 : β1 - β0 ≤ α1 - α0 :=
    rect_ineq (A := fun q p => f (update (update y a p) b q) = b)
      (B := fun q p => f (update (update y a p) b q) = a)
      (fun q p q' p' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
        (W p q p' q' h3 h4 h1 h2 h7 h8 h5 h6).2.1 h9 h11 h10)
      (fun q p q' p' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
        (W p q p' q' h3 h4 h1 h2 h7 h8 h5 h6).1 h9 h11 h10)
      (fun q p q' p' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
        have := (W p' q' p q h7 h8 h5 h6 h3 h4 h1 h2).2.2 h10 h9; linarith)
      hβ0 hβ0up hβ1 hβ1dn hα0 (fun p h1 h2 => hα0dn p h1 h2) hα1 hα1up
  linarith

/-- **Rectangle identity**: moving coordinate `a` then `b` gives the same total increment
as moving `b` then `a`. -/
lemma rect_J (hW : WMon I f) (hI : ∀ o, (I o).OrdConnected) (hb : ∀ o, BddBelow (I o))
    {y : O → ℝ} (hy : y ∈ Box I) {a b : O} (hab : a ≠ b) {s t : ℝ} (hs : s ∈ I a)
    (ht : t ∈ I b) :
    J I f y a s + J I f (update y a s) b t = J I f y b t + J I f (update y b t) a s := by
  have e1 : F I f y a = F I f (update y b (y b)) a := by rw [update_eq_self]
  have e2 : F I f y b = F I f (update y a (y a)) b := by rw [update_eq_self]
  have e3 : (update y a s) b = y b := update_of_ne hab.symm _ _
  have e4 : (update y b t) a = y a := update_of_ne hab _ _
  unfold J
  rw [e1, e2, e3, e4]
  have S := fun p0 p1 q0 q1 => rect_sorted (p0 := p0) (p1 := p1) (q0 := q0) (q1 := q1)
    hW hI hb hy hab
  rcases le_total (y a) s with h1 | h1 <;> rcases le_total (y b) t with h2 | h2
  · linarith [S _ _ _ _ (hy a) hs (hy b) ht h1 h2]
  · linarith [S _ _ _ _ (hy a) hs ht (hy b) h1 h2]
  · linarith [S _ _ _ _ hs (hy a) (hy b) ht h1 h2]
  · linarith [S _ _ _ _ hs (hy a) ht (hy b) h1 h2]

/-! ### The staircase potential -/

variable (I f) in
/-- Move the coordinates in `L` from the base point `b0` to `x`, last listed first. -/
noncomputable def stair (b0 : O → ℝ) : List O → (O → ℝ) → ℝ
  | [], _ => 0
  | o :: L, x => stair b0 L (update x o (b0 o)) + J I f (update x o (b0 o)) o (x o)

/-- `x` with the coordinates in `L` reset to the base point. -/
def reset (b0 : O → ℝ) (L : List O) (x : O → ℝ) : O → ℝ := fun o => if o ∈ L then b0 o else x o

lemma stair_move (hW : WMon I f) (hI : ∀ o, (I o).OrdConnected) (hb : ∀ o, BddBelow (I o))
    {b0 : O → ℝ} (hb0 : b0 ∈ Box I) :
    ∀ (L : List O) (x : O → ℝ), x ∈ Box I → ∀ o s, s ∈ I o →
      stair I f b0 L (update x o s) - stair I f b0 L x =
        J I f x o s - (if o ∈ L then 0 else J I f (reset b0 L x) o s) := by
  intro L
  induction L with
  | nil =>
    intro x _ o s _
    have : reset b0 [] x = x := by funext o; simp [reset]
    simp [stair, this]
  | cons o' L ih =>
    intro x hx o s hs
    simp only [stair]
    by_cases h : o = o'
    · subst h
      rw [update_idem, update_self, ite_eq_left List.mem_cons_self]
      unfold J
      rw [F_update]
      ring
    · have hy := update_mem_box hx (hb0 o')
      rw [update_comm h, update_of_ne (Ne.symm h)]
      have h1 := ih _ hy o s hs
      have h2 := rect_J hW hI hb hy h (t := x o') hs (hx o')
      rw [update_idem, update_eq_self] at h2
      have hmem : (o ∈ o' :: L) ↔ o ∈ L := by simp [h]
      have hres : reset b0 (o' :: L) x = reset b0 L (update x o' (b0 o')) := by
        funext o''
        by_cases h'' : o'' = o'
        · subst h''; simp [reset]
        · simp [reset, h'']
      by_cases hL : o ∈ L
      · rw [ite_eq_left (hmem.2 hL)]; rw [ite_eq_left hL] at h1; linarith
      · rw [ite_eq_right (fun h' => hL (hmem.1 h')), hres]; rw [ite_eq_right hL] at h1; linarith


variable [Fintype O]

variable (I f) in
/-- The potential (the bidder's indirect utility): the staircase increment from the base point
`b0`, moving every coordinate once. -/
noncomputable def potential (b0 : O → ℝ) (x : O → ℝ) : ℝ :=
  stair I f b0 (Finset.univ : Finset O).toList x

lemma potential_move (hW : WMon I f) (hI : ∀ o, (I o).OrdConnected) (hb : ∀ o, BddBelow (I o))
    {b0 : O → ℝ} (hb0 : b0 ∈ Box I) {x : O → ℝ} (hx : x ∈ Box I) {o : O} {s : ℝ}
    (hs : s ∈ I o) : potential I f b0 (update x o s) - potential I f b0 x = J I f x o s := by
  have := stair_move hW hI hb hb0 (Finset.univ : Finset O).toList x hx o s hs
  rwa [ite_eq_left (Finset.mem_toList.2 (Finset.mem_univ o)), sub_zero] at this

omit [DecidableEq O] in
lemma card_filter_lt {u w w' : O → ℝ} (o : O) (h : u o ≠ w o) (h' : u o = w' o)
    (hw : ∀ o', o' ≠ o → w' o' = w o') :
    (univ.filter fun o' => u o' ≠ w' o').card < (univ.filter fun o' => u o' ≠ w o').card := by
  apply Finset.card_lt_card
  refine ⟨fun o' ho' => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at ho' ⊢
    by_cases h'' : o' = o
    · subst h''; exact absurd h' ho'
    · rwa [hw o' h''] at ho'
  · have hmem : o ∈ univ.filter fun o' => u o' ≠ w o' := by simp [h]
    have := hsub hmem
    simp only [mem_filter, mem_univ, true_and] at this
    exact this h'

/-- Lowering coordinates other than `f u` (keeping `f u`'s coordinate) does not change the
potential. -/
lemma potential_eq_of_le (hW : WMon I f) (hI : ∀ o, (I o).OrdConnected)
    (hb : ∀ o, BddBelow (I o)) {b0 : O → ℝ} (hb0 : b0 ∈ Box I) {u : O → ℝ} (hu : u ∈ Box I) :
    ∀ n, ∀ p ∈ Box I, (univ.filter fun o => u o ≠ p o).card = n → (∀ o, p o ≤ u o) →
      p (f u) = u (f u) → potential I f b0 p = potential I f b0 u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hp hn hle ha
  by_cases hex : ∃ o, u o ≠ p o
  · obtain ⟨o, ho⟩ := hex
    have hoa : o ≠ f u := fun h => ho (h ▸ ha.symm)
    have hlt : p o < u o := lt_of_le_of_ne (hle o) (Ne.symm ho)
    set q := update p o (u o) with hq_def
    have hq : q ∈ Box I := update_mem_box hp (hu o)
    have hcard := card_filter_lt (w := p) (w' := q) o ho (by simp [q])
      (fun o' h' => by simp [q, update_of_ne h'])
    have hIH := ih _ (hn ▸ hcard) q hq rfl
      (fun o' => by
        by_cases h' : o' = o
        · subst h'; simp [q]
        · simp only [q, update_of_ne h']; exact hle o')
      (by simp only [q, update_of_ne hoa.symm]; exact ha)
    have hmove := potential_move hW hI hb hb0 hq (hp o)
    rw [show update q o (p o) = p by simp [q]] at hmove
    have hzero : ∀ r, r ≤ u o → F I f q o r = 0 := fun r hr =>
      F_eq_zero hW hq (hp o) (hu o) hlt (hI o) (fun r h1 h2 hfo => by
        have hrI : r ∈ I o := (hI o).out (hp o) (hu o) ⟨h1.le, h2.le⟩
        have hz := update_mem_box hp hrI
        have h := hW u hu _ hz
        rw [show update q o r = update p o r by simp [q]] at hfo
        rw [hfo, update_self, update_of_ne hoa.symm, ha] at h
        linarith) hr
    unfold J at hmove
    rw [hzero _ (hle o), show q o = u o by simp [q], hzero _ le_rfl] at hmove
    linarith
  · push Not at hex
    have : p = u := funext fun o => (hex o).symm
    rw [this]

/-- **Subgradient inequality**: `f u` is a subgradient of the potential at `u`. This is the
truthfulness inequality for the payment `w (f w) - potential w`. -/
theorem potential_subgrad (hW : WMon I f) (hI : ∀ o, (I o).OrdConnected)
    (hb : ∀ o, BddBelow (I o)) {b0 : O → ℝ} (hb0 : b0 ∈ Box I) :
    ∀ n, ∀ u ∈ Box I, ∀ w ∈ Box I, (univ.filter fun o => u o ≠ w o).card = n →
      potential I f b0 u + (w (f u) - u (f u)) ≤ potential I f b0 w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u hu w hw hn
  by_cases h1 : ∃ o, o ≠ f u ∧ u o < w o
  · obtain ⟨o, hoa, hlt⟩ := h1
    set v := update w o (u o) with hv_def
    have hv : v ∈ Box I := update_mem_box hw (hu o)
    have hcard := card_filter_lt (w := w) (w' := v) o hlt.ne (by simp [v])
      (fun o' h' => by simp [v, update_of_ne h'])
    have hIH := ih _ (hn ▸ hcard) u hu v hv rfl
    rw [show v (f u) = w (f u) by simp [v, update_of_ne hoa.symm]] at hIH
    have hmove := potential_move hW hI hb hb0 hv (hw o)
    rw [show update v o (w o) = w by simp [v]] at hmove
    unfold J at hmove
    rw [show v o = u o by simp [v]] at hmove
    have := F_mono (I := I) (f := f) v o hlt.le
    linarith
  by_cases h2 : u (f u) < w (f u)
  · set a := f u with ha_def
    have hra : u a ∈ lineSet I f u a := ⟨hu a, by rw [update_eq_self]⟩
    set v := update u a (w a) with hv_def
    have hv : v ∈ Box I := update_mem_box hu (hw a)
    have hfv : f v = a := (upset hW hu hra h2.le (hw a)).2
    have hcard : (univ.filter fun o => v o ≠ w o).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      refine ⟨fun o' ho' => ?_, fun hsub => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at ho' ⊢
        by_cases h'' : o' = a
        · subst h''; simp [v] at ho'
        · rwa [show v o' = u o' by simp [v, update_of_ne h'']] at ho'
      · have hmem : a ∈ univ.filter fun o' => u o' ≠ w o' := by simp [h2.ne]
        have := hsub hmem
        simp [v] at this
    have hIH := ih _ hcard v hv w hw rfl
    rw [hfv, show v a = w a by simp [v], sub_self, add_zero] at hIH
    have hmove := potential_move hW hI hb hb0 hu (hw a)
    unfold J at hmove
    rw [F_slope hb hra h2.le] at hmove
    linarith
  · push Not at h1 h2
    set a := f u with ha_def
    set w' := update w a (u a) with hw'_def
    have hw' : w' ∈ Box I := update_mem_box hw (hu a)
    have hG := potential_eq_of_le hW hI hb hb0 hu _ w' hw' rfl
      (fun o => by
        by_cases h' : o = a
        · subst h'; simp [w']
        · simp only [w', update_of_ne h']; exact h1 o h')
      (by rw [← ha_def]; simp [w'])
    have hmove := potential_move hW hI hb hb0 hw' (hw a)
    rw [show update w' a (w a) = w by simp [w']] at hmove
    unfold J at hmove
    rw [show w' a = u a by simp [w']] at hmove
    have := F_lip (I := I) (f := f) w' a h2
    linarith

/-- **Weak monotonicity suffices on a product of intervals.** For a single bidder whose value
vectors range over a product of nonempty, order-connected, bounded-below sets of reals (for
instance closed intervals `[a, b]` or `[a, ∞)`, possibly single points), every weakly
monotone choice function has a potential `U` with `U u + (w - u) · e_{f u} ≤ U w`. -/
theorem exists_potential (hW : WMon I f) (hI : ∀ o, (I o).OrdConnected)
    (hb : ∀ o, BddBelow (I o)) (hne : ∀ o, (I o).Nonempty) :
    ∃ U : (O → ℝ) → ℝ, ∀ u ∈ Box I, ∀ w ∈ Box I, U u + (w (f u) - u (f u)) ≤ U w :=
  ⟨potential I f fun o => (hne o).some, fun u hu w hw =>
    potential_subgrad hW hI hb (fun o => (hne o).some_mem) _ u hu w hw rfl⟩

end InvestmentGuarantees.SinglePlayer
