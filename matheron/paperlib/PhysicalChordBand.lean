import ScalarChordBand

/-! Undo the frequency and length normalizations in the scalar estimate.
Here λ is the physical frequency and h is the tested depth. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

open Matheron.Surface

def chordIntegral (K : Set E) (n : E) (w : ℂ) : ℂ :=
  ∫ t in Ioi (0:ℝ), (chordDiameter K n t : ℂ) * decay w t

theorem chordIntegral_scale (K : Set E) (n : E) (w : ℂ) {h l : ℝ} (ph : 0 < h) (pl : 0 < l) :
    chordIntegral K n w = (h*l) •
      ∫ t in Ioi (0:ℝ), (rescaledChord K n h l t : ℂ) * decay (h*w) t := by
  let f (t : ℝ) := (chordDiameter K n t : ℂ)*decay w t
  have eq (t : ℝ) : f (h*t) = l • ((rescaledChord K n h l t : ℂ)*decay (h*w) t) := by
    have d : decay w (h*t) = decay (h*w) t := by
      unfold decay
      rw [Complex.ofReal_mul]
      congr 1
      ring
    unfold f
    rw [d,rescaledChord,Complex.real_smul,Complex.ofReal_div,← mul_assoc,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr pl.ne')]
  have e := integral_comp_mul_left_Ioi' f 0 ph
  rw [mul_zero] at e
  change (∫ t in Ioi (0:ℝ), f t) = _
  rw [← e,mul_smul]
  simp_rw [eq]
  rw [integral_smul]

theorem physical_chord_band {K : Set E} (hK : Body K) {B V a b γ : ℝ}
    (pB : 0 < B) (hv : 2 ≤ V) (pa : 0 < a) (pb : 0 < b) (pγ : 0 < γ)
    (gap : 4*(1+b) < V*((1/8)*min (1/B) a)) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ n : E, ‖n‖ = 1 →
      GoodScale (surface (body hK)) B V n s →
      ∀ r l : ℝ, 0 < r → r*l = Real.exp (-s) →
        (surface (body hK)).real (ball n r) ≤ l →
        l ≤ (surface (body hK)).real (closedBall n r) →
      ∀ h : ℝ, a*Real.exp (-s) ≤ h → h ≤ b*Real.exp (-s) →
      ∀ w : ℂ, γ ≤ (h*w).re → ‖h*w‖ ≤ 1 →
        ((1/8)*min (1/B) a/V^8 - (1/V^9)*(4*(1+b)))^2 * (h*l) ≤
          128*(4*(1+b))*‖chordIntegral K n w‖ := by
  obtain ⟨s₀,band⟩ := scalar_chord_band hK pB hv pa pb pγ gap
  refine ⟨s₀,fun s hs n hn good r l pr scale left right h lo hi w real norm => ?_⟩
  have ph := (mul_pos pa (Real.exp_pos _)).trans_le lo
  have pl := pos_of_mul_pos_right ((Real.exp_pos _).trans_eq scale.symm) pr.le
  have test := band s hs n hn good r l pr scale left right h lo hi _ real norm
  rw [normalizedLaplace,norm_mul ((h*w)^2),norm_pow] at test
  have nz : 0 < ‖h*w‖ := (pγ.trans_le real).trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  rw [chordIntegral_scale K n w ph pl,norm_smul,Real.norm_of_nonneg (mul_pos ph pl).le]
  apply le_of_mul_le_mul_right _ (pow_pos nz 2)
  linarith only [mul_le_mul_of_nonneg_right test (mul_pos ph pl).le]

/-- For fixed comparison constants one lower multiplier suffices.
It may be chosen before the positive distance from the imaginary axis. -/
theorem chord_zero_free {K : Set E} (hK : Body K) {B a b : ℝ}
    (pB : 0 < B) (pa : 0 < a) (pb : 0 < b) :
    ∃ V ≥ (2:ℝ), ∀ γ > (0:ℝ), ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ n : E, ‖n‖ = 1 →
      GoodScale (surface (body hK)) B V n s →
      ∀ h : ℝ, a*Real.exp (-s) ≤ h → h ≤ b*Real.exp (-s) →
      ∀ w : ℂ, γ ≤ (h*w).re → ‖h*w‖ ≤ 1 → chordIntegral K n w ≠ 0 := by
  let c := (1/8)*min (1/B) a
  have pc : 0 < c := by unfold c; positivity
  obtain ⟨V,lt⟩ := exists_gt (max 2 (4*(1+b)/c))
  have hv := (le_max_left _ _).trans lt.le
  have gap := (div_lt_iff₀ pc).mp ((le_max_right _ _).trans_lt lt)
  refine ⟨V,hv,fun γ pγ => ?_⟩
  obtain ⟨s₀,band⟩ := physical_chord_band hK pB hv pa pb pγ gap
  refine ⟨s₀,fun s hs n hn good h lo hi w real norm e => ?_⟩
  have atScale := band s hs n hn good
  obtain ⟨r,l,pr,scale,left,right,_⟩ := good
  have pl := pos_of_mul_pos_right ((Real.exp_pos _).trans_eq scale.symm) pr.le
  have ph := (mul_pos pa (Real.exp_pos _)).trans_le lo
  have bd := atScale r l pr scale left right h lo hi w real norm
  rw [e,norm_zero,mul_zero] at bd
  exact bd.not_gt (mul_pos (pow_pos (CurvatureProfile.bend_gap hv gap) 2) (mul_pos ph pl))

end Matheron.Contact
