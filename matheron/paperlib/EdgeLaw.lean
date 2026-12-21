import GridZeros

/-! If all nonvertical directions share a zero with the unit square,
a boundary probability is supported on the two horizontal edges. -/
open Set MeasureTheory Filter
noncomputable section
namespace Matheron.Boundary

theorem horizontal_edges {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {x y : Z → ℝ} (cx : Continuous x) (cy : Continuous y)
    (bound : ∀ p, y p ∈ Icc (0:ℝ) 1)
    (edge : ∀ p, x p = 0 ∨ x p = 1 ∨ y p = 0 ∨ y p = 1)
    (F : ℂ → ℂ → ℂ) (rep : ∀ a b, F a b = ∫ p, Complex.exp (a*x p + b*y p) ∂μ)
    (hits : ∀ r : ℝ, ∃ z : ℂ, F z (z*r) = 0 ∧ (z ∈ periods ∨ z*r ∈ periods)) :
    ∀ᵐ p ∂μ, y p = 0 ∨ y p = 1 := by
  let b := 2 * (Real.pi : ℂ) * Complex.I
  have hb : b ∈ periods := ⟨by unfold b; exact mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero,Complex.exp_two_pi_mul_I⟩
  have no : (0:ℂ) ∉ periods := fun h => h.1 rfl
  have eq : F 0 b = 1 := by
    by_contra diff
    obtain ⟨a,ha,pa⟩ := hits 0
    simp only [Complex.ofReal_zero,mul_zero] at ha pa
    have count := countable_grid_slopes_of_ne_one (μ := μ)
      (x := fun p => (x p : ℂ)) (y := fun p => (y p : ℂ))
      (by fun_prop) (by fun_prop) (fun p => by simp [edge p]) F rep
      ⟨a,pa.resolve_right no,ha⟩ ⟨b,hb,diff⟩
    apply not_countable_univ (α := ℝ)
    apply count.mono
    intro r _
    obtain ⟨z,hz,pz⟩ := hits r
    refine ⟨z,?_,hz,pz⟩
    rintro rfl
    rw [zero_mul] at pz
    exact no (pz.elim id id)
  let Y p := Complex.exp (b * y p)
  have int : Integrable Y μ :=
    (show Continuous Y by unfold Y; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have mean : (∫ p, Y p ∂μ) = 1 := by simpa [Y,rep] using eq
  have re (p) : (Y p).re = Real.cos (2 * Real.pi * y p) := by
    unfold Y b
    rw [mul_right_comm _ Complex.I,← Complex.ofReal_ofNat (n := 2),
      ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re]
  have zero : ∫ p, 1 - (Y p).re ∂μ = 0 := by
    change ∫ p, 1 - RCLike.re (Y p) ∂μ = 0
    rw [integral_sub (integrable_const _) int.re,integral_re int,mean]
    simp
  have nn : 0 ≤ fun p => 1 - (Y p).re :=
    fun p => sub_nonneg.mpr (by rw [re]; exact Real.cos_le_one _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg nn ((integrable_const _).sub int.re)).mp zero]
    with p hp
  have one : Real.cos (2 * Real.pi * y p) = 1 := (re p).symm.trans (sub_eq_zero.mp hp).symm
  by_cases top : y p = 1
  · exact Or.inr top
  have le := bound p
  have pp := Real.pi_pos
  have pos : 0 < 2 * Real.pi := by positivity
  have e := (Real.cos_eq_one_iff_of_lt_of_lt
    ((neg_neg_of_pos pos).trans_le (mul_nonneg pos.le le.1))
    (mul_lt_of_lt_one_right pos (lt_of_le_of_ne le.2 top))).mp one
  exact Or.inl ((mul_eq_zero.mp e).resolve_left pos.ne')

end Matheron.Boundary
