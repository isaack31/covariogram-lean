import RelativeTents
import WeightedChords

/-! Explicit all-frequency comparison for the area transform.
The bound is positive when exp(x) > 1+x+|y| in width-one coordinates. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem relative_transform {L : ℝ → ℝ} {z : ℂ} (cc : ConcaveOn ℝ (Ioo 0 1) L)
    (nn : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ L t) (px : 0 < z.re) :
    chordRatio z * (unitTransform z.re L).re ≤ (unitTransform z L).re := by
  obtain ⟨P,sf,_,rep⟩ := tent_representation cc nn
  obtain ⟨_,ji,e⟩ := unit_decomposition P rep px
  obtain ⟨_,xi,f⟩ := unit_decomposition P rep (show 0 < (z.re:ℂ).re from px)
  have le := integral_mono_ae (xi.const_mul (chordRatio z)) ji
    (P.support.mono fun _ ps => tent_comparison px ps)
  rw [integral_const_mul] at le
  rw [e,f]
  obtain ⟨left,right⟩ := affine_comparison px
  linarith only [le,mul_le_mul_of_nonneg_left left P.base,mul_le_mul_of_nonneg_left right P.slope]

variable {K : Set E} {n : E} {w : ℂ}

theorem chord_real_positive (hK : Body K) (hn : ‖n‖ = 1) (w : ℂ) :
    0 < (chordIntegral K n w.re).re := by
  rw [← planeKernel_mass hK hn]
  apply (integral_pos_iff_support_of_nonneg (μ := volume.restrict K)
    (fun y => norm_nonneg (planeKernel K n w y))
    ((planeKernel_continuous K n w).norm.continuousOn.integrableOn_compact hK.compact)).mpr
  have full : Function.support (fun y => ‖planeKernel K n w y‖) = univ :=
    eq_univ_of_forall fun _ => norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)
  rw [full,Measure.restrict_apply_univ]
  exact (isOpen_interior.measure_pos volume hK.full).trans_le (measure_mono interior_subset)

theorem chord_comparison (hK : Body K) (hn : ‖n‖ = 1) (px : 0 < w.re) :
    chordRatio (normalWidth K n*w) * w.re^2 * (chordIntegral K n w.re).re ≤
      (w^2*chordIntegral K n w).re := by
  have pw := (middle_chord hK hn).1
  have p : 0 < ((normalWidth K n:ℂ)*w).re := by
    rw [Complex.re_ofReal_mul]
    exact mul_pos pw px
  have cmp := relative_transform (scaled_concave hK hn) (fun _ _ => diam_nonneg) p
  rw [Complex.re_ofReal_mul,Complex.ofReal_mul,unit_chord hK hn,unit_chord hK hn,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,← Complex.ofReal_pow,Complex.re_ofReal_mul] at cmp
  apply le_of_mul_le_mul_left _ pw
  linarith only [cmp]

theorem chord_zero_free_exp (hK : Body K) (hn : ‖n‖ = 1) (px : 0 < w.re)
    (gap : 1+normalWidth K n*w.re+normalWidth K n*|w.im| <
      Real.exp (normalWidth K n*w.re)) : chordIntegral K n w ≠ 0 := by
  have pw := (middle_chord hK hn).1
  have pr : 0 < chordRatio (normalWidth K n*w) := by
    rw [chordRatio,Complex.re_ofReal_mul,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      zero_mul,add_zero,abs_mul,abs_of_pos pw]
    exact sub_pos.mpr ((div_lt_one (by linarith [mul_nonneg pw.le (abs_nonneg w.im)])).mpr
      (by linarith))
  have h := chord_comparison hK hn px
  intro eq
  rw [eq,mul_zero,Complex.zero_re] at h
  exact h.not_gt (mul_pos (mul_pos pr (pow_pos px 2)) (chord_real_positive hK hn w))

theorem weighted_chord_comparison (hK : Body K) (hn : ‖n‖ = 1) (px : 0 < w.re)
    {q : E → ℂ} (int : IntegrableOn (fun y => q y * planeKernel K n w y) K)
    (small : ‖w‖^2 * (∫ y in K, ‖q y-1‖ * ‖planeKernel K n w y‖) <
      chordRatio (normalWidth K n*w) * w.re^2 * (∫ y in K, ‖planeKernel K n w y‖)) :
    (∫ y in K, q y * planeKernel K n w y) ≠ 0 := by
  apply weighted_chord_of_small hK hn int
  rw [planeKernel_mass hK hn] at small
  exact small.trans_le (chord_comparison hK hn px)

end Matheron.Contact
