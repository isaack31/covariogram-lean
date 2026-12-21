import TentMajor
import ConcaveChord

/-! The diagonal bound for a decreasing concave profile. The measure
of slope drops need not be finite. Its weighted first moment suffices. -/
open Real MeasureTheory Set Matheron.Corner
noncomputable section
namespace Matheron.FourRays

theorem profile_major {p : ℝ → ℝ} {x z : ℝ}
    (cc : ConcaveOn ℝ (Icc 0 1) p) (anti : AntitoneOn p (Icc 0 1))
    (nn : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ p s)
    (hx : x ∈ Ico (0:ℝ) 1) (gap : p 0 ≤ 2*p x)
    (lo : 4.69 ≤ z) (hi : z < 2*π) (scale : z*x = 3.32) :
    profileRay p z ≤ 0 := by
  have hz : 0 < z := by linarith only [lo]
  obtain ⟨B,hb,flat,tent⟩ := tent_major lo hi scale
  obtain ⟨m,ρ,hm,sf,im,supp,rep⟩ := decreasing_profile cc anti nn
  have at0 : p 0 = m + ∫ a, 1-a ∂ρ := by
    rw [rep 0 ⟨le_rfl,zero_lt_one⟩]
    congr 1
    exact integral_congr_ae (supp.mono fun a ha => by simp only [max_eq_right ha.1])
  rw [at0,rep x hx] at gap
  have ix : Integrable (fun a : ℝ => 1-max x a) ρ := by
    refine im.mono' (by fun_prop) ?_
    filter_upwards [supp] with a ha
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (max_le hx.2.le ha.2))]
    exact sub_le_sub_left (le_max_right _ _) _
  have i := integral_mono_ae (chord_diff_integrable im z) ((im.sub (ix.const_mul 2)).const_mul B)
    (supp.mono fun a ha => tent a ha)
  simp only [Pi.sub_apply] at i
  rw [integral_const_mul,integral_sub im (ix.const_mul _),integral_const_mul] at i
  apply nonpos_of_mul_nonpos_right _ (sq_pos_of_ne_zero hz.ne')
  rw [profile_as_chord rep,chord_transform m im supp z hz.ne']
  linarith only [i,mul_nonpos_of_nonneg_of_nonpos hm flat,mul_le_mul_of_nonneg_left gap hb]

end Matheron.FourRays
