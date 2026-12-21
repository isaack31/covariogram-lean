import Mathlib.Analysis.Calculus.ParametricIntegral
import ChordFrequency
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

/-! The Fourier transform of an even chord density represented by its
slope drops. Their total mass may be infinite at the boundary. -/
open Set Real MeasureTheory
open scoped ENNReal
noncomputable section
namespace Matheron.Corner

private theorem cos_primitive {t : ℝ} (ht : t ≠ 0) (s : ℝ) :
    HasDerivAt (fun x => sin (t*x)/t) (cos (t*s)) s := by
  simpa only [mul_div_cancel_right₀ _ ht] using
    ((hasDerivAt_const_mul (x := s) t).sin.div_const t)

open intervalIntegral in
theorem chord_integral {t a : ℝ} (ht : t ≠ 0) (ha : a ∈ Icc (0:ℝ) 1) :
    (∫ s in (0:ℝ)..1, cos (t*s) * (1-max s a)) = (cos (t*a)-cos t)/t^2 := by
  let f (s : ℝ) := cos (t*s) * (1-max s a)
  have c : Continuous f := by unfold f; fun_prop
  have l : ∀ s ∈ uIcc 0 a, HasDerivAt (fun x => sin (t*x)/t*(1-a)) (f s) s := by
    rw [uIcc_of_le ha.1]
    intro s hs
    unfold f
    rw [max_eq_right hs.2]
    exact (cos_primitive ht s).mul_const _
  have r : ∀ s ∈ uIcc a 1,
      HasDerivAt (fun x => sin (t*x)/t*(1-x) - cos (t*x)/t^2) (f s) s := by
    rw [uIcc_of_le ha.2]
    intro s hs
    unfold f
    rw [max_eq_left hs.1]
    convert ((cos_primitive ht s).mul ((hasDerivAt_id' s).const_sub 1)).sub
      ((hasDerivAt_const_mul (x := s) t).cos.div_const (t^2)) using 1
    field_simp
    ring
  have i : IntervalIntegrable f volume 0 a := c.intervalIntegrable _ _
  have j : IntervalIntegrable f volume a 1 := c.intervalIntegrable _ _
  change (∫ s in (0:ℝ)..1, f s) = _
  rw [← integral_add_adjacent_intervals i j,integral_eq_sub_of_hasDerivAt l i,
    integral_eq_sub_of_hasDerivAt r j,mul_zero,sin_zero,mul_one]
  ring

variable {ρ : Measure ℝ} [SFinite ρ]

theorem chord_swap (t : ℝ) (hi : Integrable (fun a : ℝ => 1-a) ρ) :
    IntegrableOn (fun s => cos (t*s) * (∫ a, 1-max s a ∂ρ)) (Ioc (0:ℝ) 1) ∧
    (∫ s in Ioc (0:ℝ) 1, cos (t*s) * (∫ a, 1-max s a ∂ρ)) =
      ∫ a, (∫ s in Ioc (0:ℝ) 1, cos (t*s) * (1-max s a)) ∂ρ := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have ae : ∀ᵐ p : ℝ × ℝ ∂μ.prod ρ, p.1 ∈ Ioc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have h : Integrable (Function.uncurry (fun s a : ℝ => cos (t*s) * (1-max s a)))
      (μ.prod ρ) := by
    refine (hi.comp_snd μ).mono (by unfold Function.uncurry; fun_prop) ?_
    filter_upwards [ae] with p hp
    change ‖cos (t*p.1) * (1-max p.1 p.2)‖ ≤ ‖1-p.2‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans ?_
    rcases le_total p.1 p.2 with e|e
    · rw [max_eq_right e]
    · rw [max_eq_left e,abs_of_nonneg (sub_nonneg.mpr hp.2)]
      exact (sub_le_sub_left e 1).trans (le_abs_self _)
  simp_rw [← integral_const_mul]
  exact ⟨h.integral_prod_left,integral_integral_swap h⟩

/-- Twice the cosine integral over the right half of the profile.
The endpoint value c accounts for a possible flat end. -/
def chordRay (ρ : Measure ℝ) (c t : ℝ) : ℂ :=
  ↑(2 * ∫ s in Ioc (0:ℝ) 1, cos (t*s) * (c + ∫ a, 1-max s a ∂ρ))

theorem chord_transform (c : ℝ) (hi : Integrable (fun a : ℝ => 1-a) ρ)
    (supp : ∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ≠ 0) :
    t^2 * (chordRay ρ c t).re = 2*c*t*sin t + 2 * ∫ a, cos (t*a) - cos t ∂ρ := by
  have cm : Continuous (fun s => cos (t*s)) := by fun_prop
  have ic : IntegrableOn (fun s => cos (t*s)) (Ioc (0:ℝ) 1) :=
    (cm.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have int : (∫ s in Ioc (0:ℝ) 1, cos (t*s)) = sin t / t := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => cos_primitive ht s)
        (cm.intervalIntegrable _ _)]
    simp
  obtain ⟨i,eq⟩ := chord_swap t hi
  have step : (∫ s in Ioc (0:ℝ) 1, cos (t*s) * (∫ a, 1-max s a ∂ρ)) =
      (∫ a, cos (t*a) - cos t ∂ρ)/t^2 := by
    rw [eq,← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [supp] with a ha
    rw [← intervalIntegral.integral_of_le zero_le_one,chord_integral ht ha]
  simp only [chordRay,Complex.ofReal_re,mul_add (cos (t * _)) c]
  rw [integral_add (ic.mul_const c) i,step,integral_mul_const,int]
  field_simp

open Filter in
theorem chordRay_differentiable (c : ℝ) (hi : Integrable (fun a : ℝ => 1-a) ρ) :
    Differentiable ℝ (fun t => (chordRay ρ c t).re) := by
  let p (s : ℝ) := c + ∫ a, 1-max s a ∂ρ
  have i : IntegrableOn p (Ioc (0:ℝ) 1) := by
    have j : IntegrableOn (fun s => ∫ a, 1-max s a ∂ρ) (Ioc (0:ℝ) 1) := by
      simpa only [zero_mul,cos_zero,one_mul] using (chord_swap 0 hi).1
    exact (integrableOn_const measure_Ioc_lt_top.ne).add j
  let F (t s : ℝ) := cos (t*s) * p s
  let D (t s : ℝ) := -sin (t*s) * s * p s
  have ig (t : ℝ) : IntegrableOn (F t) (Ioc (0:ℝ) 1) :=
    Integrable.bdd_mul i (show Continuous (fun s => cos (t*s)) by fun_prop).aestronglyMeasurable
      (Eventually.of_forall fun s => (Real.norm_eq_abs (cos (t*s))).trans_le (abs_cos_le_one _))
  have bd : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1), ∀ t ∈ (univ : Set ℝ), ‖D t s‖ ≤ ‖p s‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs t _
    simp only [D,norm_mul,norm_neg,Real.norm_eq_abs,abs_of_pos hs.1]
    exact mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_left hs.1.le (abs_sin_le_one _)).trans hs.2)
  simp only [chordRay,Complex.ofReal_re]
  refine (differentiable_const _).mul ?_
  intro t
  have md := (show Continuous (fun s => -sin (t*s) * s) by fun_prop).aestronglyMeasurable.mul
    i.aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (x₀ := t) (s := univ) univ_mem (.of_forall fun x => (ig x).1) (ig t) md bd i.norm
    (.of_forall fun s x _ => (hasDerivAt_mul_const (x := x) s).cos.mul_const (p s))).2.differentiableAt

theorem chord_roots (c : ℝ) (hi : Integrable (fun a : ℝ => 1-a) ρ)
    (supp : ∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1) (mass : 0 < ρ (Ico 0 1)) :
    ∀ j : ℕ, 0 < j → ∃ t : ℝ, π < t ∧ |t - j*π| ≤ π ∧ chordRay ρ c t = 0 := by
  exact roots_of_chord ρ (chordRay_differentiable c hi).continuous (fun _ => Complex.ofReal_im _) mass hi
    (chord_grid (chord_transform c hi supp))

variable {X : Type*} [MeasurableSpace X]

/-- At one zero of the density transform both comparison transforms
are nonzero. The two estimates on their cosine integrals remain inputs. -/
theorem common_chord_frequency (c : ℝ) (hi : Integrable (fun a : ℝ => 1-a) ρ)
    (supp : ∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1) (nonflat : 0 < ρ (Ico 0 1))
    (m : Measure ℝ) (mass : m univ = ∞) (support : ∀ᵐ v ∂m, 0 < v ∧ π*v ≤ 1/4)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : X → ℝ} (hs : Measurable s) (C M : ℝ)
    (estimate : ∀ t : ℝ, π < t → chordRay ρ c t = 0 → ∀ σ : Measure X, σ = μ ∨ σ = ν →
      defectMass m t ≤ ENNReal.ofReal (M + C * t * |∫ x, cos (t * s x) ∂σ|)) :
    ∃ t, π < t ∧ chordRay ρ c t = 0 ∧ phase μ s t * phase ν s t ≠ 0 :=
  common_frequency m mass support μ ν hs _ (chord_roots c hi supp nonflat) C M estimate

end Matheron.Corner
