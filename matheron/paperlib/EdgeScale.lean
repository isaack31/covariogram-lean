import EdgeWaves
import SideTail

/-! Reconstruction in the normalized planar chart. The horizontal
segment has transform 2 sinc, including at the origin. -/
open Set MeasureTheory Filter Matheron.Fibre
open scoped Topology Real
noncomputable section
namespace Matheron.DoubleTilt.Turn.Edge

def horizontal (w : ℂ) : ℝ →L[ℝ] ℂ := (w * Complex.I) • Complex.ofRealCLM

def verticalFreq (n : ℕ) (z : ℂ) := ((n:ℂ) * (π:ℂ) + z) * Complex.I

def normalizer (n : ℕ) : ℂ := (-1:ℂ)^n * ((n:ℂ) * (π:ℂ)) / 4

private theorem oscillatory (w : ℂ) :
    Complex.exp (w * Complex.I) - Complex.exp (-(w * Complex.I)) =
      2 * Complex.I * Complex.sin w := by
  rw [← neg_mul,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  ring

private theorem interval (w : ℂ) :
    (∫ x in Icc (-1:ℝ) 1, Complex.exp (w * Complex.I * (x:ℂ))) = 2 * sinc w := by
  by_cases hw : w = 0
  · rw [hw,sinc_zero]
    simp only [zero_mul,Complex.exp_zero,setIntegral_const,Complex.real_smul,
      Real.volume_real_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    norm_num
  have nz := mul_ne_zero hw Complex.I_ne_zero
  change moment (w * Complex.I) (Icc (-1:ℝ) 1) = _
  rw [interval_moment nz (by norm_num : (-1:ℝ) ≤ 1),Complex.ofReal_one,Complex.ofReal_neg,
    Complex.ofReal_one,mul_one,mul_neg_one,oscillatory,← sinc_eq]
  apply (div_eq_iff nz).mpr
  ring

private theorem face_integral (p : ℂ × ℂ) (h : ℝ) :
    (∫ x in Icc (-1:ℝ) 1, wave p (x,h)) =
      2 * sinc p.1 * Complex.exp (p.2 * Complex.I * (h:ℂ)) := by
  simp only [wave,Complex.exp_add]
  rw [integral_mul_const,interval]

private theorem face_difference (p : ℂ × ℂ) :
    (∫ x in Icc (-1:ℝ) 1, wave p (x,1)) -
      (∫ x in Icc (-1:ℝ) 1, wave p (x,-1)) =
      (4 * Complex.I) * (sinc p.1 * Complex.sin p.2) := by
  rw [face_integral,face_integral,Complex.ofReal_neg,Complex.ofReal_one,
    mul_one,mul_neg_one,← mul_sub,oscillatory]
  ring

private theorem mode_eq (a : ℝ → ℝ) (n : ℕ) (p : ℂ × ℂ) (x : ℝ) :
    mode a n p x = (-1:ℂ)^n * (Complex.exp (horizontal p.1 x) *
      Complex.exp (verticalFreq n p.2 * (a x:ℂ))) := by
  have hor : horizontal p.1 x = p.1 * Complex.I * (x:ℂ) := rfl
  have ver : verticalFreq n p.2 = freq n + p.2 * Complex.I := by
    rw [verticalFreq,freq,add_mul]
  rw [mode,wave,phase_shift,hor,ver,add_mul,Complex.exp_add,Complex.exp_add]
  ring

variable {S : Set (ℝ × ℝ)} {D : Set ℝ} {a b : ℝ → ℝ}

private theorem slices (k : IsCompact S) (cv : Convex ℝ S)
    (A : EndAt S D a (-1) 1) (B : EndAt S D b 1 (-1)) (n : ℕ) (p : ℂ × ℂ) :
    (∫ x in D, mode b n p x) - (∫ x in D, mode a n p x) =
      (-1:ℂ)^n * verticalFreq n p.2 * Z S (horizontal p.1) (verticalFreq n p.2) := by
  refine (integral_sub (B.mode_int k n p) (A.mode_int k n p)).symm.trans ?_
  rw [mul_assoc,vertical k cv A B,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change mode b n p x - mode a n p x = _
  rw [mode_eq,mode_eq,mul_sub,mul_sub]

private def divisor (i : Input) : ℂ :=
  (4 * Complex.I) * (1 + i.2.2 * ((i.1:ℂ) * (π:ℂ))⁻¹)

private theorem divisor_limit (p : ℂ × ℂ) :
    Tendsto divisor (near p) (𝓝 (4 * Complex.I)) := by
  have base : Tendsto (fun n : ℕ => ((n:ℝ) * π)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos).inv_tendsto_atTop
  have small : Tendsto (fun i : Input => ((i.1:ℂ) * (π:ℂ))⁻¹) (near p) (𝓝 0) := by
    have r : Tendsto (fun i : Input => ((i.1:ℝ) * π)⁻¹) (near p) (𝓝 0) :=
      base.comp tendsto_fst
    simpa only [Complex.ofReal_zero,Complex.ofReal_inv,Complex.ofReal_mul,
      Complex.ofReal_natCast,Function.comp_def] using
      ((Complex.continuous_ofReal.tendsto 0).comp r)
  have z : Tendsto (fun i : Input => i.2.2) (near p) (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp tendsto_snd
  unfold divisor
  simpa only [mul_zero,add_zero,mul_one] using
    (((z.mul small).const_add (1:ℂ)).const_mul (4 * Complex.I))

theorem chart_limit (k : IsCompact S) (cv : Convex ℝ S)
    (bound : ∀ z ∈ S, |z.2| ≤ 1)
    (top : ∀ x : ℝ, (x,1) ∈ S ↔ |x| ≤ 1)
    (bottom : ∀ x : ℝ, (x,-1) ∈ S ↔ |x| ≤ 1) (p : ℂ × ℂ) :
    Tendsto (fun i : Input => normalizer i.1 *
      Z S (horizontal i.2.1) (verticalFreq i.1 i.2.2)) (near p)
      (𝓝 (sinc p.1 * Complex.sin p.2)) := by
  obtain ⟨a,b,A,B⟩ := endpoints k ⟨0,(bottom 0).mpr (by norm_num)⟩
    ⟨0,(top 0).mpr (by norm_num)⟩ (fun x y h => abs_le.mp (bound (x,y) h))
  have hi (z) (hz : z ∈ S) : z.2 ≤ 1 := (abs_le.mp (bound z hz)).2
  have main := (B.limit k cv hi (.inl rfl) top p).sub (A.limit k cv hi (.inr rfl) bottom p)
  rw [face_difference] at main
  have nz : 4 * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have d := divisor_limit p
  have lim := main.div d nz
  rw [mul_div_cancel_left₀ _ nz] at lim
  refine lim.congr' ?_
  have nlim : Tendsto (fun i : Input => i.1) (near p) atTop := tendsto_fst
  filter_upwards [nlim.eventually (eventually_gt_atTop 0),d.eventually_ne nz] with i hn hd
  apply (div_eq_iff hd).mpr
  change (∫ x in Prod.fst '' S, mode b i.1 i.2 x) -
    (∫ x in Prod.fst '' S, mode a i.1 i.2 x) =
    normalizer i.1 * Z S (horizontal i.2.1) (verticalFreq i.1 i.2.2) * divisor i
  rw [slices k cv A B]
  have ni : (i.1:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have np : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold verticalFreq normalizer divisor
  field_simp

end Matheron.DoubleTilt.Turn.Edge
