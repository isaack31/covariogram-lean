import CommonFrequency
import Mathlib.Topology.Order.IntermediateValue

/-! A chord identity at multiples of π implies the root condition
used to choose a common frequency. The identity is undivided. -/
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace Matheron.Corner

def chordWeight (j : ℕ) (a : ℝ) : ℝ :=
  1 - Real.cos (j * Real.pi - a * (j * Real.pi))

theorem chord_grid {Z : ℝ → ℂ} {ρ : Measure ℝ} {c : ℝ}
    (rep : ∀ t : ℝ, t ≠ 0 → t^2 * (Z t).re = 2*c*t*Real.sin t +
      2 * ∫ a, Real.cos (t*a) - Real.cos t ∂ρ) (j : ℕ) (hj : 0 < j) :
    (j * π)^2 * ((-1 : ℝ)^j * (Z (j * π)).re) =
      -2 * ∫ a, chordWeight j a ∂ρ := by
  have nz := (mul_pos (Nat.cast_pos.mpr hj : (0 : ℝ) < j) Real.pi_pos).ne'
  have w : chordWeight j = fun a : ℝ =>
      -((-1 : ℝ)^j) * (Real.cos (j*π*a) - Real.cos (j*π)) := by
    funext a
    rw [chordWeight,Real.cos_nat_mul_pi_sub,Real.cos_nat_mul_pi,
      mul_comm a ((j:ℝ)*π),neg_mul,mul_sub,← mul_pow,neg_mul_neg,one_mul,one_pow]
    ring
  rw [mul_left_comm,rep _ nz,Real.sin_nat_mul_pi,mul_zero,zero_add,w,integral_const_mul]
  ring

theorem chord_integrable {m : Measure ℝ}
    (h : Integrable (fun a : ℝ => 1 - a) m) (t : ℝ) :
    Integrable (fun a : ℝ => 1 - cos (t - a*t)) m := by
  have cont : Continuous (fun a : ℝ => 1 - cos (t - a*t)) :=
    continuous_const.sub (Real.continuous_cos.comp (continuous_const.sub (continuous_id.mul continuous_const)))
  refine (h.const_mul t).mono cont.aestronglyMeasurable ?_
  filter_upwards with a
  simpa only [Real.norm_eq_abs,cos_zero,zero_sub,abs_neg,
    show t * (1-a) = t - a*t by ring] using abs_cos_sub_cos_le 0 (t - a*t)

theorem chord_sign (Z : ℝ → ℂ) (μ : Measure ℝ)
    (mass : 0 < μ (Ico 0 1)) (int : Integrable (chordWeight 1) μ)
    (rep : ∀ j : ℕ, 0 < j → (j * Real.pi)^2 *
      ((-1 : ℝ)^j * (Z (j * Real.pi)).re) =
      -2 * ∫ a, chordWeight j a ∂μ) :
    (∀ j : ℕ, 0 < j → (-1 : ℝ)^j * (Z (j * Real.pi)).re ≤ 0) ∧
      Z Real.pi ≠ 0 := by
  have nn (j : ℕ) : 0 ≤ chordWeight j := fun _ => sub_nonneg.mpr (Real.cos_le_one _)
  constructor
  · intro j hj
    have jp : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
    have pos := pow_pos (mul_pos jp Real.pi_pos) 2
    apply nonpos_of_mul_nonpos_right _ pos
    rw [rep j hj]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (integral_nonneg (nn j))
  · have sub : Ico (0 : ℝ) 1 ⊆ Function.support (chordWeight 1) := by
      intro a ha
      have lt : 0 < Real.pi - a * Real.pi := sub_pos.mpr (mul_lt_of_lt_one_left Real.pi_pos ha.2)
      have le := sub_le_self Real.pi (mul_nonneg ha.1 Real.pi_pos.le)
      have h := Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨lt.le,le⟩ lt
      simpa only [Function.mem_support, chordWeight, Nat.cast_one, one_mul, Real.cos_zero] using
        (sub_pos.mpr h).ne'
    have hp := (integral_pos_iff_support_of_nonneg (nn 1) int).mpr (mass.trans_le (measure_mono sub))
    intro hz
    have h := rep 1 Nat.one_pos
    simp only [Nat.cast_one,one_mul,hz,Complex.zero_re,mul_zero] at h
    linarith

theorem roots_of_signs {Z : ℝ → ℂ}
    (hc : Continuous (fun t => (Z t).re)) (hr : ∀ t, (Z t).im = 0)
    (initial : Z π ≠ 0)
    (hs : ∀ j : ℕ, 0 < j → (-1:ℝ)^j * (Z (j*π)).re ≤ 0) :
    ∀ j : ℕ, 0 < j → ∃ t : ℝ, π < t ∧ |t - j*π| ≤ π ∧ Z t = 0 := by
  intro j hj
  let f (t : ℝ) := (-1:ℝ)^j * (Z t).re
  have cont : Continuous f := continuous_const.mul hc
  have hi := hs (j+1) (by omega)
  rw [pow_succ,Nat.cast_add,Nat.cast_one] at hi
  have a : (j:ℝ)*π ≤ (j+1:ℝ)*π := by linarith [pi_pos]
  obtain ⟨t,⟨l,u⟩,z⟩ := intermediate_value_Icc a cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f (j*π)) (f ((j+1:ℝ)*π)) from
      ⟨hs j hj,by dsimp only [f]; linarith⟩)
  have ez : Z t = 0 := Complex.ext
    ((mul_eq_zero.mp z).resolve_left (pow_ne_zero _ (by norm_num))) (hr t)
  have b : π ≤ (j:ℝ)*π := le_mul_of_one_le_left pi_pos.le (by exact_mod_cast hj)
  exact ⟨t,lt_of_le_of_ne (b.trans l) (fun h => initial (h.symm ▸ ez)),
    abs_le.mpr ⟨by linarith [pi_pos],by linarith⟩,ez⟩

theorem roots_of_chord {Z : ℝ → ℂ} (ρ : Measure ℝ)
    (hc : Continuous (fun t => (Z t).re)) (hr : ∀ t, (Z t).im = 0)
    (mass : 0 < ρ (Ico 0 1)) (h : Integrable (fun a : ℝ => 1 - a) ρ)
    (rep : ∀ j : ℕ, 0 < j → (j * π)^2 * ((-1 : ℝ)^j * (Z (j * π)).re) =
      -2 * ∫ a, chordWeight j a ∂ρ) :
    ∀ j : ℕ, 0 < j → ∃ t : ℝ, π < t ∧ |t - j*π| ≤ π ∧ Z t = 0 := by
  have int : Integrable (chordWeight 1) ρ := chord_integrable h ((1:ℕ)*π)
  have signs := chord_sign Z ρ mass int rep
  exact roots_of_signs hc hr signs.2 signs.1

end Matheron.Corner
