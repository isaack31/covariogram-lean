import CutExhaustion
import ZeroSublevels

/-! The two halves share a single unit phase after recentering.
The moduli are taken after adding the two complex integrals. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
open MeasureTheory Real Matheron.Contact.Oscillation
open scoped ENNReal

open Jumps

namespace SupportedPhase
variable (p : SupportedPhase) {x y r s t k : ℝ} {n m : ℕ}

theorem half_identity (cl : p.ClosedCuts) (k t d : ℝ) (n : ℕ) :
    ‖(p.half cl (by norm_num : |(-1:ℝ)| = 1) t).cut k d n +
      (p.half cl abs_one t).cut k d n‖ =
    ‖profileWave (Icc (p.atSlope t - p.reach t (-1) (grid n))
      (p.atSlope t + p.reach t 1 (grid n))) p.φ k (t+d)‖ := by
  let c := p.atSlope t
  let l := p.reach t (-1) (grid n)
  let r := p.reach t 1 (grid n)
  let g (u : ℝ) := k * (p.φ u - (t+d)*u)
  let f (u : ℝ) := E (g u)
  let P := Complex.I * E (-g c)
  have mag : ‖P‖ = 1 := by simp [P]
  have sg : |(-1:ℝ)| = 1 := by norm_num
  have shift {σ : ℝ} (h : |σ| = 1) (u : ℝ) :
      (p.half cl h t).integrand k d u = P * (k:ℂ) * f (c+σ*u) := by
    change (k * Complex.I) * phase (k * Complex.I) (d * σ) u (p.centered t (σ*u)) = _
    unfold P f E phase
    rw [show Complex.I * Complex.exp (↑(- -g c) * Complex.I) * k *
      Complex.exp (↑(-g (c+σ*u)) * Complex.I) =
      (k * Complex.I) * (Complex.exp (↑(- -g c) * Complex.I) *
        Complex.exp (↑(-g (c+σ*u)) * Complex.I)) by ring, ← Complex.exp_add]
    congr 2
    unfold g centered c
    push_cast
    ring
  have L : (p.half cl sg t).cut k d n =
      P * (k:ℂ) * ∫ u in c-l..c, f u := by
    change (∫ u in (0:ℝ)..l, (p.half cl sg t).integrand k d u) = _
    simp only [shift sg, neg_one_mul, ← sub_eq_add_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left f c,sub_zero]
  have R : (p.half cl abs_one t).cut k d n =
      P * (k:ℂ) * ∫ u in c..c+r, f u := by
    change (∫ u in (0:ℝ)..r, (p.half cl abs_one t).integrand k d u) = _
    simp only [shift abs_one, one_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_left f c,add_zero]
  have m : Measurable g := measurable_const.mul (p.measurable.sub (measurable_const.mul measurable_id))
  have id (u : ℝ) : Complex.exp (↑(k*((t+d)*u-p.φ u)) * Complex.I) = f u := by
    rw [show k*((t+d)*u-p.φ u) = -g u by unfold g; ring]
    rfl
  have le : c-l ≤ c+r := sub_le_self _ (p.reach_mem cl sg t (grid_nn _)).1 |>.trans
    (le_add_of_nonneg_right (p.reach_mem cl abs_one t (grid_nn _)).1)
  rw [L, R, ← mul_add, intervalIntegral.integral_add_adjacent_intervals
    (show IntervalIntegrable f volume (c-l) c from Matheron.Contact.Oscillation.integrable m _ _)
    (show IntervalIntegrable f volume c (c+r) from Matheron.Contact.Oscillation.integrable m _ _),
    mul_assoc, norm_mul, mag, one_mul, intervalIntegral.integral_of_le le, profileWave]
  simp_rw [id, integral_Icc_eq_integral_Ioc]
  rfl

theorem half_limit (cl : p.ClosedCuts) (pk : 0 < k) (t d : ℝ) :
    Tendsto (fun n => ‖(p.half cl (by norm_num : |(-1:ℝ)| = 1) t).cut k d n +
      (p.half cl abs_one t).cut k d n‖) atTop (𝓝 ‖p.H k (t+d)‖) :=
  (p.sublevel_limit cl pk t (t+d)).norm.congr' (Eventually.of_forall fun n =>
    (p.half_identity cl k t d n).symm)

theorem pair (cl : p.ClosedCuts) (nt : p.domain.Nontrivial) {a : ℝ} (pa : 0 < a) (t : ℝ) :
    Nonempty (SublevelPair (p.H 1) (p.H a) a t) := by
  have sg : |(-1:ℝ)| = 1 := by norm_num
  let l := p.half cl sg t
  let r := p.half cl abs_one t
  refine ⟨⟨p.centered t,?_,l,r,?_,Eventually.of_forall (p.half_limit cl zero_lt_one t),
    Eventually.of_forall (p.half_limit cl pa t)⟩⟩
  · exact ((p.measurable.comp (measurable_const.add measurable_id)).sub
      measurable_const).sub (measurable_const.mul measurable_id)
  obtain ⟨u,hu,ne⟩ := nt.exists_ne (p.atSlope t)
  rcases ne.lt_or_gt with lt|gt
  · have z : 0 < l.length 1 := p.reach_positive cl sg t (sub_pos.mpr lt)
      (by rw [show p.atSlope t + -1*(p.atSlope t-u) = u by ring]; exact hu)
    exact add_pos_of_pos_of_nonneg z (r.len_nn _)
  · have z : 0 < r.length 1 := p.reach_positive cl abs_one t (sub_pos.mpr gt) (by simpa using hu)
    exact add_pos_of_nonneg_of_pos (l.len_nn _) z

end SupportedPhase

end Matheron.Contact
