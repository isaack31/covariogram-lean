import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith

open Set
namespace Matheron.Edge

/-- Two affine chord endpoints with the same slope on a nontrivial strip. -/
structure Strip (D : Set ℝ) (a b : ℝ → ℝ) where
  l : ℝ
  r : ℝ
  m : ℝ
  u : ℝ
  v : ℝ
  left : l ∈ D
  right : r ∈ D
  lt : l < r
  lower : ∀ t ∈ Icc l r, a t = m*t + u
  upper : ∀ t ∈ Icc l r, b t = m*t + v

variable {D : Set ℝ} {a b : ℝ → ℝ}

private theorem extend_lower {l r m u : ℝ} (ha : ConvexOn ℝ D a)
    (hl : l ∈ D) (hr : r ∈ D) (lt : l < r)
    (line : ∀ t ∈ Icc l r, a t = m*t+u) (t : ℝ) (ht : t ∈ D) :
    m*t+u ≤ a t := by
  have L := line l (left_mem_Icc.mpr lt.le)
  have R := line r (right_mem_Icc.mpr lt.le)
  have slope : (a r - a l) / (r - l) = m := by
    rw [div_eq_iff (sub_ne_zero.mpr lt.ne'), R, L]; ring
  rcases lt_or_ge t l with h|h
  · have H := ha.slope_mono_adjacent ht hr h lt
    rw [slope, div_le_iff₀ (sub_pos.mpr h), L] at H
    linarith
  rcases lt_or_ge r t with k|k
  · have H := ha.slope_mono_adjacent hl ht lt k
    rw [slope, le_div_iff₀ (sub_pos.mpr k), R] at H
    linarith
  exact (line _ ⟨h,k⟩).ge

/-- A constant-width strip realizes the global maximum of the width.
Both supporting lines extend across the whole base. -/
theorem Strip.support (s : Strip D a b) (ha : ConvexOn ℝ D a) (hb : ConcaveOn ℝ D b)
    (t : ℝ) (ht : t ∈ D) :
    s.m*t + s.u ≤ a t ∧ b t ≤ s.m*t+s.v ∧ b t - a t ≤ s.v - s.u := by
  have low := extend_lower ha s.left s.right s.lt s.lower t ht
  have line (x : ℝ) (hx : x ∈ Icc s.l s.r) :
      (-b) x = -s.m*x + -s.v := by rw [Pi.neg_apply, s.upper _ hx]; ring
  have up := extend_lower hb.neg s.left s.right s.lt line t ht
  rw [Pi.neg_apply] at up
  exact ⟨low, by linarith, by linarith⟩

private theorem Strip.width_le (s r : Strip D a b) (ha : ConvexOn ℝ D a)
    (hb : ConcaveOn ℝ D b) : s.v - s.u ≤ r.v - r.u := by
  have bound := (r.support ha hb _ s.left).2.2
  have hl := left_mem_Icc.mpr s.lt.le
  rw [s.upper _ hl, s.lower _ hl] at bound
  linarith

/-- Different local plateaus share exactly the same two lines. -/
theorem Strip.unique (s r : Strip D a b) (ha : ConvexOn ℝ D a) (hb : ConcaveOn ℝ D b) :
    s.m = r.m ∧ s.u = r.u ∧ s.v = r.v := by
  have w := le_antisymm (s.width_le r ha hb) (r.width_le s ha hb)
  have coincide (x : ℝ) (hx : x ∈ Icc s.l s.r) (hd : x ∈ D) :
      s.m*x + s.u = r.m*x + r.u := by
    obtain ⟨h,g,_⟩ := r.support ha hb x hd
    rw [s.lower x hx] at h
    rw [s.upper x hx] at g
    linarith
  have L := coincide _ (left_mem_Icc.mpr s.lt.le) s.left
  have R := coincide _ (right_mem_Icc.mpr s.lt.le) s.right
  have m : s.m = r.m := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr s.lt.ne')
    linarith
  rw [m] at L
  exact ⟨m, by linarith, by linarith⟩

end Matheron.Edge
