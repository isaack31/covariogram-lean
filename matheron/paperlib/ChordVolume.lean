import ChordMass
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Filter MeasureTheory Set
open scoped Topology
namespace Matheron.Edge

private theorem fifth_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    5 * y ^ 4 * (y - x) ≥ y ^ 5 - x ^ 5 := by
  have p : 0 ≤ (x - y)^2 * (x^3 + 2*x^2*y + 3*x*y^2 + 4*y^3) := by positivity
  linarith only [p]

/-- Three values of a concave fifth root bound the jump of the
one-sided derivatives of the volume. The central value is at zero. -/
theorem jump_le_secant {w : ℝ → ℝ} {d J : ℝ} (hd : 0 < d)
    (nn : ∀ t ∈ Icc (-d) d, 0 ≤ w t) (conc : ConcaveOn ℝ (Icc (-d) d) w)
    (jump : Tendsto (fun h => (2*w 0^5 - w (-h)^5 - w h^5) / h) (𝓝[>] 0) (𝓝 J)) :
    J ≤ 5*w 0^4 * (2*w 0 - w (-d) - w d) / d := by
  have mid : (0 : ℝ) ∈ Icc (-d) d := ⟨neg_nonpos.mpr hd.le,hd.le⟩
  apply le_of_tendsto jump
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)]
    with h hp lt
  change 0 < h at hp
  change h < d at lt
  have hm : h ∈ Icc (-d) d := ⟨mid.1.trans hp.le,lt.le⟩
  have nhm : -h ∈ Icc (-d) d := ⟨neg_le_neg lt.le, (neg_nonpos.mpr hp.le).trans hd.le⟩
  have interp (x : ℝ) (hx : x ∈ Icc (-d) d) :
      d * (w 0 - w (h/d*x)) ≤ h * (w 0 - w x) := by
    have H := conc.2 mid hx (sub_nonneg.mpr (div_le_one_of_le₀ lt.le hd.le))
      (div_nonneg hp.le hd.le) (sub_add_cancel 1 (h/d))
    simp only [smul_eq_mul, mul_zero, zero_add] at H
    field_simp at H
    rw [div_mul_eq_mul_div]
    linarith only [H]
  have l := interp (-d) (left_mem_Icc.mpr (neg_le_self hd.le))
  have r := interp d (right_mem_Icc.mpr (neg_le_self hd.le))
  rw [mul_neg, div_mul_cancel₀ _ hd.ne'] at l
  rw [div_mul_cancel₀ _ hd.ne'] at r
  have H := add_le_add (fifth_tangent (nn _ nhm) (nn _ mid))
    (fifth_tangent (nn _ hm) (nn _ mid))
  have H' := mul_le_mul_of_nonneg_left (add_le_add l r)
    (show (0 : ℝ) ≤ 5 * w 0^4 by positivity)
  rw [div_le_div_iff₀ hp hd]
  linarith only [mul_le_mul_of_nonneg_right H hd.le,H']

/-- Numerical obstruction to a nonconstant edge quotient. Here A is
the mass at the selected vertex, ν is the rest of the projected jump
measure and w is the fifth root of the section volume. -/
theorem three_sections {ν : Measure ℝ} [IsFiniteMeasure ν] {A d : ℝ} {c : ℂ}
    {w : ℝ → ℝ} (hd : 0 < d) (nn : ∀ t ∈ Icc (-d) d, 0 ≤ w t)
    (conc : ConcaveOn ℝ (Icc (-d) d) w)
    (jump : Tendsto (fun h => (2*w 0^5 - w (-h)^5 - w h^5) / h) (𝓝[>] 0)
      (𝓝 (A + ν.real univ)))
    (right : ∀ᵐ s ∂ν, 0 ≤ s)
    (acc : ∀ r : ℝ, 0 < r → 0 < ν (Ioo 0 r))
    (hc : c.re ≤ 0)
    (zero : A + (∫ s : ℝ, (Complex.exp (c * s)).re ∂ν) = 0) :
    2*A*d < 5*w 0^4 * (2*w 0 - w (-d) - w d) := by
  have H := (le_div_iff₀ hd).mp (jump_le_secant hd nn conc jump)
  apply lt_of_lt_of_le _ H
  exact mul_lt_mul_of_pos_right (by linarith only [atom_lt_remainder right acc hc zero]) hd

end Matheron.Edge
