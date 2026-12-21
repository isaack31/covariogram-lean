import HalfLevels

/-! Recover the value of the original phase on positive-length bands.
The right endpoint is included even if the next band has length zero. -/
open Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Jumps

open MeasureTheory Set Real

namespace Half
variable {ψ : ℝ → ℝ} (s : Half ψ)

theorem value {n : ℕ} (zero : s.sine n = 0) (pos : 0 < s.slope n)
    (v : ℝ) (hv : v ∈ Icc 0 (2*π)) :
    ψ (s.σ * (s.length n + v * s.slope n)) = grid n + v := by
  let x := s.length n + v * s.slope n
  let y := ψ (s.σ*x)
  have he : s.D (grid n + v) = x := s.linear zero v hv
  have p := add_nonneg (grid_nn n) hv.1
  have mem : x ∈ Icc 0 (s.D (grid n + v)) :=
    ⟨add_nonneg (s.len_nn _) (mul_nonneg hv.1 pos.le), he.ge⟩
  have hy : 0 ≤ y := s.nonneg _ p x mem
  have sub : x ≤ s.D y := (s.sublevel _ p x mem y hy).mp le_rfl
  change y = grid n + v
  refine le_antisymm ((s.sublevel _ p x mem _ p).mpr he.ge) (le_of_not_gt fun lt => ?_)
  rcases hv.1.eq_or_lt with hz | hp
  · subst v
    rw [add_zero] at lt
    have H := s.concave.slope_anti_adjacent (mem_Ici.mpr hy)
      (mem_Ici.mpr (grid_nn (n+1))) lt (grid_mono (Nat.lt_succ_self _))
    rw [show grid (n+1) - grid n = 2*π by rw [grid_step, add_sub_cancel_left]] at H
    have le : s.D (grid n) ≤ s.D y := by simpa [x,length] using sub
    exact (pos.trans_le H).not_ge (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr le) (sub_nonneg.mpr lt.le))
  · obtain ⟨u,hu,uv⟩ := exists_between (max_lt hp (by linarith : y - grid n < v))
    rw [max_lt_iff] at hu
    have b := sub.trans (s.mono (by linarith [hu.2] : y ≤ grid n + u))
    rw [s.linear zero u ⟨hu.1.le, uv.le.trans hv.2⟩] at b
    exact (mul_lt_mul_of_pos_right uv pos).not_ge (le_of_add_le_add_left b)

def side (base : s.D 0 = 0) : Side where
  σ := s.σ
  sign := s.sign
  x := s.length
  r := grid
  θ := s.slope
  base := by simp [length, base]
  start := grid_zero
  levels := grid_mono
  mono := s.slope_mono
  nonneg := s.slope_nn
  zero := s.slope_zero
  step := s.step

theorem affine (base : s.D 0 = 0) (zero : ∀ n, s.sine n = 0) :
    (s.side base).AffineLevels ψ := by
  intro n pos v hv
  change v ∈ Icc 0 (grid (n+1) - grid n) at hv
  rw [grid_step, add_sub_cancel_left] at hv
  exact s.value (zero n) pos v hv

def integrand (b d u : ℝ) : ℂ :=
  (b * Complex.I) * phase (b * Complex.I) (d * s.σ) u (ψ (s.σ*u))

def cut (b d : ℝ) (n : ℕ) := ∫ u in (0:ℝ)..s.length n, s.integrand b d u

theorem center (u : ℝ) :
    s.integrand 1 0 u = Complex.I * Complex.exp (↑(-ψ (s.σ*u)) * Complex.I) := by
  simp only [integrand,phase,Complex.ofReal_one,one_mul,zero_mul,zero_sub]
  rw [mul_comm Complex.I (↑(-ψ (s.σ*u)) : ℂ)]

theorem integrable (m : Measurable ψ) (x y : ℝ) :
    IntervalIntegrable (s.integrand 1 0) volume x y := by
  rw [intervalIntegrable_iff]
  apply (intervalIntegrable_iff.mp (intervalIntegrable_const (a := x) (b := y)
    (μ := volume) (c := (1:ℝ)))).mono'
  · rw [funext s.center]
    exact (measurable_const.mul
      ((Complex.continuous_ofReal.measurable.comp
        (m.comp (measurable_const.mul measurable_id)).neg).mul measurable_const).cexp).aestronglyMeasurable
  · exact Eventually.of_forall fun u => by
      rw [s.center, norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem initial : s.cut 1 0 0 = (s.D 0 : ℂ) * Complex.I := by
  have val (u : ℝ) (hu : u ∈ Icc 0 (s.D 0)) : ψ (s.σ*u) = 0 :=
    le_antisymm ((s.sublevel 0 le_rfl u hu 0 le_rfl).mpr hu.2) (s.nonneg 0 le_rfl u hu)
  rw [cut, length, grid_zero]
  calc
    _ = ∫ _u in (0:ℝ)..s.D 0, Complex.I := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le s.base]
      intro u hu
      simp [s.center, val u hu]
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]

theorem increment (m : Measurable ψ) (n : ℕ) :
    s.cut 1 0 (n+1) = s.cut 1 0 n + ∫ u in s.length n..s.length (n+1), s.integrand 1 0 u :=
  (intervalIntegral.integral_add_adjacent_intervals (s.integrable m _ _)
    (s.integrable m _ _)).symm

theorem re_step (m : Measurable ψ) (n : ℕ) :
    (s.cut 1 0 (n+1)).re = (s.cut 1 0 n).re + s.sine n := by
  rw [s.increment m, Complex.add_re]
  congr 1
  have e := Complex.reCLM.intervalIntegral_comp_comm
    (s.integrable m (s.length n) (s.length (n+1)))
  simp only [Complex.reCLM_apply, s.center, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, Complex.exp_ofReal_mul_I_im, sin_neg, sub_neg_eq_add, zero_add] at e
  rw [intervalIntegral.integral_of_le (s.len_mono (Nat.le_succ n))] at e
  simp_rw [s.center]
  exact e.symm

end Half

end Matheron.Contact.Jumps
