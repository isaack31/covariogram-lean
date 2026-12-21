import ChordQuotient
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The first zero is simple for a represented profile other than
a constant or a pure tent. An endpoint atom of the representing measure
at 1 has no effect on the profile. -/
open Real MeasureTheory Set Filter
noncomputable section
namespace Matheron.Corner

variable {ρ : Measure ℝ} [SFinite ρ] {c t : ℝ}

private theorem chord_two_pi_neg (c : ℝ) (hi : Integrable (fun a : ℝ => 1-a) ρ)
    (supp : ∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1) (mass : 0 < ρ (Ioo 0 1)) :
    (chordRay ρ c (2*π)).re < 0 := by
  have sub : Ioo (0:ℝ) 1 ⊆ Function.support (chordWeight 2) := by
    intro a ha
    have lo : 0 < 2*π - a*(2*π) :=
      sub_pos.mpr (mul_lt_of_lt_one_left Real.two_pi_pos ha.2)
    have up : 2*π - a*(2*π) < 2*π := sub_lt_self _ (mul_pos ha.1 Real.two_pi_pos)
    simp only [Function.mem_support,chordWeight,Nat.cast_ofNat]
    intro h
    exact lo.ne' ((Real.cos_eq_one_iff_of_lt_of_lt
      ((neg_lt_zero.mpr Real.two_pi_pos).trans lo) up).mp (sub_eq_zero.mp h).symm)
  have nn : 0 ≤ chordWeight 2 := fun _ => sub_nonneg.mpr (Real.cos_le_one _)
  have int : Integrable (chordWeight 2) ρ := chord_integrable hi ((2:ℕ)*π)
  have hp := (integral_pos_iff_support_of_nonneg nn int).mpr (mass.trans_le (measure_mono sub))
  have grid := chord_grid (chord_transform c hi supp) 2 (by decide)
  simp only [Nat.cast_ofNat,neg_one_sq,one_mul] at grid
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (2 * π))
  rw [grid,mul_zero]
  exact mul_neg_of_neg_of_pos (by norm_num) hp

private theorem chord_zero_ends (hc : 0 < c)
    (hi : Integrable (fun a : ℝ => 1-a) ρ)
    (supp : ∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1) (mass : 0 < ρ (Ico 0 1))
    (empty : ρ (Ioo 0 1) = 0) :
    ∃ t ∈ Ioo π (2*π), chordRay ρ c t = 0 := by
  let m := ∫ a, 1-a ∂ρ
  have hm : 0 < m := chord_moment_pos hi supp mass
  have avoid : ∀ᵐ a ∂ρ, a ∉ Ioo (0:ℝ) 1 := by
    exact ae_iff.mpr (by simpa only [not_not,ofPred_mem_eq] using empty)
  have eq (t : ℝ) : (∫ a, cos (t*a) - cos t ∂ρ) = m*(1-cos t) := by
    dsimp only [m]
    rw [← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [supp,avoid] with a ha h
    rcases ha.1.eq_or_lt with h0 | h0
    · simp [← h0]
    · have h1 : a = 1 := le_antisymm ha.2 (le_of_not_gt fun hl => h ⟨h0,hl⟩)
      simp [h1]
  let g (x : ℝ) := 2*c*x*cos x + m*sin x
  have gn : g π < 0 := by
    simpa only [g,cos_pi,sin_pi,mul_neg_one,mul_zero,add_zero] using
      neg_neg_of_pos (mul_pos (mul_pos zero_lt_two hc) pi_pos)
  have gp : 0 < g (π/2) := by simpa [g] using hm
  obtain ⟨x,hx,hg⟩ := intermediate_value_Ioo' (half_le_self pi_pos.le)
    (show Continuous g by unfold g; fun_prop).continuousOn
    (show (0:ℝ) ∈ Ioo (g π) (g (π/2)) from ⟨gn,gp⟩)
  have nz : 2*x ≠ 0 := by linarith [pi_pos,hx.1]
  refine ⟨2*x,⟨by linarith [hx.1],by linarith [hx.2]⟩,Complex.ext ?_ (Complex.ofReal_im _)⟩
  rw [Complex.zero_re]
  refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 nz)
  rw [chord_transform c hi supp _ nz,eq,sin_two_mul,cos_two_mul,cos_sq']
  calc
    _ = 4*sin x*g x := by dsimp only [g]; ring
    _ = 0 := by rw [hg,mul_zero]

private theorem open_zero (hc : 0 ≤ c) (hi : Integrable (fun a : ℝ => 1-a) ρ)
    (supp : ∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1) (mass : 0 < ρ (Ico 0 1))
    (nt : 0 < c ∨ 0 < ρ (Ioo 0 1)) :
    ∃ t ∈ Ioo π (2*π), chordRay ρ c t = 0 := by
  rcases (show 0 ≤ ρ (Ioo 0 1) from bot_le).eq_or_lt with h|h
  · exact chord_zero_ends (nt.resolve_right h.not_lt) hi supp mass h.symm
  have high := chord_two_pi_neg c hi supp h
  have low := chord_positive hc hi supp mass (show π ∈ Ioc (0:ℝ) π from ⟨pi_pos,le_rfl⟩)
  obtain ⟨t,ht,eq⟩ := intermediate_value_Ioo' (show π ≤ 2*π by linarith [pi_pos])
    (chordRay_differentiable c hi).continuous.continuousOn
    (show (0:ℝ) ∈ Ioo (chordRay ρ c (2*π)).re (chordRay ρ c π).re from ⟨high,low⟩)
  exact ⟨t,ht,Complex.ext eq (Complex.ofReal_im _)⟩

theorem slope_at_chord_root {F : ℝ → ℝ} {M t R : ℝ}
    (ht : t < R) (hs : sin t ≠ 0)
    (hz : F t = 0) (df : DifferentiableAt ℝ F t)
    (grow : ∀ y, t < y → y < R →
      M*(y-t) ≤ y^2*F y/(2*sin y) - t^2*F t/(2*sin t)) :
    M ≤ t^2 / (2*sin t) * deriv F t := by
  let A := fun s : ℝ => s^2 / (2*sin s)
  have da : DifferentiableAt ℝ A t := by
    unfold A
    refine DifferentiableAt.fun_div ?_ ?_ (mul_ne_zero (by norm_num) hs)
    all_goals fun_prop
  have d : HasDerivAt (fun s => A s * F s) (A t * deriv F t) t := by
    simpa only [hz,mul_zero,zero_add] using da.hasDerivAt.fun_mul df.hasDerivAt
  have low : M ≤ A t * deriv F t := by
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp d).2
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with y hy hy'
    rw [slope_def_field]
    apply (le_div_iff₀ (sub_pos.mpr (show t < y from hy))).mpr
    simpa only [A,div_mul_eq_mul_div₀] using grow y hy hy'
  exact low

private theorem neg_deriv_at_root {F : ℝ → ℝ} {M t : ℝ}
    (hm : 0 < M) (ht : t ∈ Ioo π (2*π))
    (hz : F t = 0) (df : DifferentiableAt ℝ F t)
    (grow : ∀ y, t < y → y < 2*π →
      M*(y-t) ≤ y^2*F y/(2*sin y) - t^2*F t/(2*sin t)) :
    deriv F t < 0 := by
  have hs : sin t < 0 := by
    have h := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht.1) (by linarith only [ht.2])
    rwa [sin_sub_pi,neg_pos] at h
  have low := slope_at_chord_root ht.2 hs.ne hz df grow
  exact neg_of_mul_pos_right (hm.trans_le low)
    (div_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith))

/-- The only positive zero below 2π belongs to (π,2π), and is simple. -/
theorem first_chord_zero (hc : 0 ≤ c) (hi : Integrable (fun a : ℝ => 1-a) ρ)
    (supp : ∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1) (mass : 0 < ρ (Ico 0 1))
    (nt : 0 < c ∨ 0 < ρ (Ioo 0 1)) :
    ∃ t ∈ Ioo π (2*π), chordRay ρ c t = 0 ∧
      deriv (fun s => (chordRay ρ c s).re) t < 0 ∧
      ∀ u ∈ Ioo (0:ℝ) (2*π), chordRay ρ c u = 0 → u = t := by
  obtain ⟨t,ht,hz⟩ := open_zero hc hi supp mass nt
  have m : 0 < c + (∫ a, 1-a ∂ρ)/2 :=
    add_pos_of_nonneg_of_pos hc (half_pos (chord_moment_pos hi supp mass))
  refine ⟨t,ht,hz,neg_deriv_at_root m ht (by rw [hz,Complex.zero_re])
    (chordRay_differentiable c hi t) ?_,?_⟩
  · exact fun y hy hy' => chord_secant c hi supp ht ⟨ht.1.trans hy,hy'⟩ hy
  intro u hu eq
  have high : π < u := by
    by_contra! h
    have pos := chord_positive hc hi supp mass (show u ∈ Ioc (0:ℝ) π from ⟨hu.1,h⟩)
    simp [eq] at pos
  have mono : StrictMonoOn (chordQuotient ρ c) (Ioo π (2*π)) := by
    intro x hx y hy lt
    exact sub_pos.mp ((mul_pos m (sub_pos.mpr lt)).trans_le (chord_secant c hi supp hx hy lt))
  exact mono.injOn ⟨high,hu.2⟩ ht (by simp [chordQuotient,eq,hz])

end Matheron.Corner
