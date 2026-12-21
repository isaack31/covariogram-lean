import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity

/-! Euler's product on the imaginary axis. Radii are measured in units
of π. Omitting its first term gives the comparison for an extra quartet. -/
open Filter Finset
open scoped Real Topology
noncomputable section
namespace Matheron.DoubleTilt

def band (t r : ℝ) : ℝ := 1 + (t / π / r)^2

theorem band_pos (t r : ℝ) : 0 < band t r := by
  unfold band
  positivity

theorem band_le {t r s : ℝ} (ht : 0 ≤ t) (hr : 0 < r) (le : r ≤ s) :
    band t s ≤ band t r := by
  have hs := hr.trans_le le
  unfold band
  gcongr

theorem euler_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => ∏ j ∈ range n, band t (j+1)) atTop (𝓝 (Real.sinh t / t)) := by
  let z : ℂ := ↑(t / π) * Complex.I
  have p : (π : ℂ) * z = (t : ℂ) * Complex.I := by
    unfold z
    rw [← mul_assoc,← Complex.ofReal_mul,
      mul_div_cancel₀ _ Real.pi_pos.ne']
  have fac (j : ℕ) : 1 - z^2 / ((j : ℂ) + 1)^2 = (band t (j+1) : ℂ) := by
    rw [band,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow,
      Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast,
      div_pow]
    simp only [z,mul_pow,Complex.I_sq,mul_neg_one,neg_div,sub_neg_eq_add]
  have h := Complex.tendsto_euler_sin_prod z
  simp only [p,fac,Complex.sin_mul_I,← Complex.ofReal_sinh,
    ← Complex.ofReal_prod] at h
  have nz := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero
  have lim := h.div_const ((t:ℂ)*Complex.I)
  simp only [mul_div_cancel_left₀ _ nz,mul_div_mul_right _ _ Complex.I_ne_zero,
    ← Complex.ofReal_div] at lim
  exact Filter.tendsto_ofReal_iff.mp lim

theorem euler_tail {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (∏ j ∈ range n, band t (j+2)) * band t 1) atTop
      (𝓝 (Real.sinh t / t)) := by
  refine ((euler_limit ht).comp (tendsto_add_atTop_nat 1)).congr (fun n => ?_)
  rw [Function.comp_apply,prod_range_succ']
  simp [Nat.cast_add,add_assoc,show (1:ℝ)+1=2 by norm_num]

/-- At one sufficiently large positive parameter, four extra factors
cost more than the missing first term of Euler's product. -/
theorem quartet_cost {R : ℝ} (p : 0 < R) :
    ∃ t : ℝ, 0 < t ∧ Real.exp (2*t) * band t 1 ^ 2 <
      (t / R)^8 * (Real.sinh t / t)^2 := by
  let t := 8 * R^4 + 1
  have ge : 1 ≤ t := by unfold t; exact le_add_of_nonneg_left (by positivity)
  have ht : 0 < t := zero_lt_one.trans_le ge
  have hb : band t 1 ≤ 2 * t^2 := by
    rw [band,div_one]
    have h := div_le_self ht.le (show 1 ≤ π by linarith [Real.one_le_pi_div_two])
    nlinarith [sq_le_sq₀ (by positivity : 0 ≤ t/π) ht.le |>.mpr h]
  have hs : Real.exp t / 4 ≤ Real.sinh t := by
    have low := Real.add_one_le_exp t
    have hi := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
    rw [Real.sinh_eq]
    linarith
  refine ⟨t,ht,?_⟩
  have step : Real.exp t * band t 1 < (t/R)^4 * (Real.sinh t/t) := by
    calc
      _ ≤ Real.exp t * (2*t^2) := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ < (t/R)^4 * (Real.exp t/4/t) := by
        field_simp
        linarith [show t = 8*R^4+1 from rfl]
      _ ≤ _ := by gcongr
  rw [two_mul,Real.exp_add,← sq,← mul_pow,show 8 = 4*2 from rfl,pow_mul,← mul_pow]
  exact pow_lt_pow_left₀ step (mul_nonneg (Real.exp_pos _).le (band_pos _ _).le) (by decide)

end Matheron.DoubleTilt
