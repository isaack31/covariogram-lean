import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open Filter MeasureTheory Set
open scoped Topology
namespace Matheron.Edge

/-- At a zero of a Laplace transform in the left half-plane, the
mass away from the initial atom must strictly exceed that atom if
the rest of the measure accumulates at zero from the right.
Only the real part of the zero equation is needed. -/
theorem atom_lt_remainder {ν : Measure ℝ} [IsFiniteMeasure ν] {A : ℝ} {c : ℂ}
    (right : ∀ᵐ s ∂ν, 0 ≤ s)
    (acc : ∀ r : ℝ, 0 < r → 0 < ν (Ioo 0 r))
    (hc : c.re ≤ 0)
    (zero : A + (∫ s : ℝ, (Complex.exp (c * s)).re ∂ν) = 0) :
    A < ν.real univ := by
  let f (s : ℝ) := (Complex.exp (c * s)).re
  have ct : Continuous f := by unfold f; fun_prop
  have ctrl : ∀ᵐ s ∂ν, |f s| ≤ 1 := by
    filter_upwards [right] with s h
    apply (Complex.abs_re_le_norm _).trans
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hc h
  have int : Integrable f ν := by
    refine (integrable_const (1 : ℝ)).mono' ct.aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs] using ctrl
  have nn : 0 ≤ᵐ[ν] fun s => 1 + f s := by
    filter_upwards [ctrl] with s hs
    exact neg_le_iff_add_nonneg'.mp (abs_le.mp hs).1
  have near : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < 1 + f s :=
    (continuous_const.add ct).continuousAt.eventually (lt_mem_nhds (by simp [f]))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp near
  have small : Ioo (0 : ℝ) r ⊆ Function.support (fun s => 1 + f s) := by
    intro s hs
    exact (h (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2)).ne'
  have strict := (integral_pos_iff_support_of_nonneg_ae nn
    ((integrable_const (1 : ℝ)).add int)).mpr ((acc r hr).trans_le (measure_mono small))
  rw [integral_add (integrable_const (1 : ℝ)) int, integral_const, smul_eq_mul, mul_one] at strict
  change A + (∫ s, f s ∂ν) = 0 at zero
  linarith

end Matheron.Edge
