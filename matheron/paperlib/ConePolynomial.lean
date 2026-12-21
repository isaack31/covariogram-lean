import SectorGrowth
import RealDiameter
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! A logarithmic bound on the real diameter and a fixed open sector
without zeros give subexponential growth on the oblique rays. -/
open Set Filter Complex Metric InnerProductSpace
open scoped Topology Real ComplexConjugate
noncomputable section
namespace Matheron.Liu

private theorem disk_estimate {c : ℝ} (hc : |c| = 1) {w : ℂ}
    (hw : w ∈ ball (c:ℂ) (1/1024)) : 512*|w.im| < |w.re| ∧ ‖w‖ ≤ 2 := by
  rw [mem_ball,dist_eq_norm] at hw
  have i := (Complex.abs_im_le_norm _).trans_lt hw
  have r := (Complex.abs_re_le_norm _).trans_lt hw
  simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at i
  simp only [Complex.sub_re,Complex.ofReal_re] at r
  have h := abs_sub_abs_le_abs_sub c w.re
  rw [hc,abs_sub_comm] at h
  have b := norm_sub_norm_le w (c:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,hc] at b
  constructor <;> linarith

private theorem inclined {h : ℂ → ℂ} {A B : ℝ} (dh : Differentiable ℂ h)
    (sym : ∀ z, h (conj z) = conj (h z)) (a : 0 < A) (b : 0 ≤ B)
    (growth : ∀ z, ‖h z‖ ≤ A * Real.exp (B*‖z‖))
    (cone : ∀ z : ℂ, h z = 0 → |z.re| ≤ 512*|z.im|)
    (real : ∀ x : ℝ, x ≠ 0 →
      Tendsto (fun t : ℝ => Real.log ‖h (t * (x:ℂ))‖ / t) atTop (𝓝 0))
    {c : ℝ} (hc : |c| = 1) {w : ℂ} (hw : w ∈ ball (c:ℂ) (1/1024)) :
    Tendsto (fun t : ℝ => Real.log ‖h (t*w)‖ / t) atTop (𝓝 0) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro T lim
  let R (n : ℕ) := max (T n) 1
  have one (n) : 1 ≤ R n := le_max_right _ _
  have rp (n) : 0 < R n := lt_of_lt_of_le zero_lt_one (one n)
  have large : Tendsto R atTop atTop := tendsto_atTop_mono (fun n => le_max_left _ _) lim
  let D := ball (c:ℂ) (1/1024)
  have nz (n : ℕ) (z : ℂ) (hz : z ∈ D) : h (R n * z) ≠ 0 := by
    intro e
    have le := cone _ e
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,add_zero,abs_mul,abs_of_pos (rp n)] at le
    rw [mul_left_comm] at le
    exact (disk_estimate hc hz).1.not_ge ((mul_le_mul_iff_right₀ (rp n)).mp le)
  let H (n : ℕ) (z : ℂ) := Real.log ‖h (R n * z)‖ / R n
  have hm (n) : HarmonicOnNhd (H n) D := by
    intro z hz
    have an : AnalyticAt ℂ (fun u : ℂ => h (R n * u)) z :=
      (dh.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
    simpa only [H,div_eq_inv_mul,Pi.smul_def,smul_eq_mul] using
      (an.harmonicAt_log_norm (nz n z hz)).const_smul (c := (R n)⁻¹)
  have bd (n) (z : ℂ) (hz : z ∈ D) : H n z ≤ A + 2*B := by
    have m := Real.log_le_log (norm_pos_iff.mpr (nz n z hz)) (growth _)
    rw [Real.log_mul a.ne' (Real.exp_pos _).ne',Real.log_exp,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (rp n).le] at m
    apply (div_le_iff₀ (rp n)).mpr
    have r := mul_le_mul_of_nonneg_left (disk_estimate hc hz).2
      (mul_nonneg b (rp n).le)
    linarith only [m,r,Real.log_le_self a.le,mul_le_mul_of_nonneg_left (one n) a.le]
  have line (x : ℝ) (hx : (x:ℂ) ∈ D) :
      Tendsto (fun n => H n x) atTop (𝓝 (x*0)) := by
    have ne : x ≠ 0 := by
      intro e
      have z := (disk_estimate hc hx).1
      simp [e] at z
    rw [mul_zero]
    exact (real x ne).comp large
  have t := diameter_limit (by norm_num : (0:ℝ) < 1/1024) hm bd line hw
  have q := t.div_const 2
  rw [mul_zero,zero_div] at q
  refine q.congr' ?_
  filter_upwards [lim.eventually (eventually_ge_atTop (1:ℝ))] with n hn
  have eq : H n (conj w) = H n w := by
    have e : (R n:ℂ) * conj w = conj ((R n:ℂ)*w) := by simp
    unfold H
    rw [e,sym,Complex.norm_conj]
  rw [eq,← two_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [H,R,max_eq_left hn,Function.comp_apply]

theorem polynomial_in_cone {h : ℂ → ℂ} {A B C : ℝ} {d : ℕ}
    (dh : Differentiable ℂ h) (sym : ∀ z, h (conj z) = conj (h z))
    (a : 0 < A) (b : 0 ≤ B) (c : 0 ≤ C)
    (growth : ∀ z, ‖h z‖ ≤ A * Real.exp (B*‖z‖))
    (axis : ∀ x : ℝ, ‖h x‖ ≤ C * ‖1 + (-x) * I‖^d)
    (cone : ∀ z : ℂ, h z = 0 → |z.re| ≤ 512*|z.im|)
    (real : ∀ x : ℝ, x ≠ 0 →
      Tendsto (fun t : ℝ => Real.log ‖h (t * (x:ℂ))‖ / t) atTop (𝓝 0)) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ d ∧ h = P.eval := by
  apply polynomial_of_oblique dh sym a.le b c growth axis (by norm_num : (0:ℝ) < 1/1024)
  intro w hw ε he
  have lim : Tendsto (fun t : ℝ => Real.log ‖h (t*w)‖ / t) atTop (𝓝 0) := by
    rcases hw with pos|neg
    · exact inclined dh sym a b growth cone real (c := 1) (by simp) (by simpa using pos)
    · exact inclined dh sym a b growth cone real (c := -1) (by simp) (by simpa using neg)
  filter_upwards [lim.eventually (gt_mem_nhds he),eventually_gt_atTop (0:ℝ)] with t ht pt
  by_cases z : h (t*w) = 0
  · rw [z,norm_zero]
    exact (Real.exp_pos _).le
  rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr z),mul_comm t ε]
  exact ((div_lt_iff₀ pt).mp ht).le

end Matheron.Liu
