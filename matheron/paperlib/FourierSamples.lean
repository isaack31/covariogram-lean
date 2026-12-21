import EndRows
import SectionSpectrum
import Contact

/-! The ambient bodies live in X. Their contact sections live in E.
The second ambient transform is reflected. Translation phases can be
included in the normalization without changing its modulus. -/
open Set Filter MeasureTheory Matheron.Liu
open scoped FourierTransform ComplexConjugate Topology
noncomputable section
namespace Matheron.Contact
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P Q R S : Set E}
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {K L : Set X}
open scoped unitInterval

/-- A common sequence of normal frequencies and one fixed vertical lift.
Angles are in radians. The scale is the reciprocal cap normalization. -/
structure NormalSweep (K : Set X) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : ℂ) where
  normal : ℕ → X
  unit : ∀ j, ‖normal j‖ = 1
  lift : E →L[ℝ] X
  rate : ℕ → ℝ
  high : Tendsto rate atTop atTop
  scale : ℕ → ℝ
  large : Tendsto scale atTop atTop
  width : ℕ → ℝ
  width_eq : ∀ j, width j = supportValue K 0 (normal j) + supportValue K 0 (-normal j)
  positive : ∀ j, 0 < width j
  phase : Tendsto (fun j => Complex.exp (↑(-rate j * width j) * Complex.I))
    atTop (𝓝 (ρ / (‖ρ‖:ℂ)))

variable {ρ : ℂ}

/-- At θ = π the angular frequency offset is π/width, equivalent to
1/(2 width) in the Fourier convention of mathlib. -/
def NormalSweep.frequency (N : NormalSweep K E ρ) (ξ : E) (θ : ℝ) (j : ℕ) :=
  (-((N.rate j + θ / N.width j) / (2 * Real.pi))) • N.normal j + N.lift ξ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem NormalSweep.frequency_high (N : NormalSweep K E ρ) (ξ : E) {θ : ℝ} (hθ : 0 ≤ θ) :
    Tendsto (fun j => ‖N.frequency ξ θ j‖) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [N.high.eventually (eventually_ge_atTop ((M + ‖N.lift ξ‖)*(2*Real.pi)))]
    with j hj
  have low : M + ‖N.lift ξ‖ ≤ (N.rate j + θ/N.width j)/(2*Real.pi) :=
    (le_div_iff₀ (by positivity)).mpr
      (hj.trans (le_add_of_nonneg_right (div_nonneg hθ (N.positive j).le)))
  have high := norm_sub_le (N.frequency ξ θ j) (N.lift ξ)
  unfold frequency at high
  rw [add_sub_cancel_right,norm_smul,N.unit,mul_one,norm_neg,Real.norm_eq_abs] at high
  exact le_of_add_le_add_right ((low.trans (le_abs_self _)).trans high)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem NormalSweep.opposite (N : NormalSweep K E ρ) :
    Tendsto (fun j => Complex.exp
      (↑(-(N.rate j + Real.pi / N.width j) * N.width j) * Complex.I))
      atTop (𝓝 (-(ρ / (‖ρ‖:ℂ)))) := by
  refine N.phase.neg.congr' (Eventually.of_forall fun j => ?_)
  have e : -(N.rate j + Real.pi / N.width j) * N.width j =
      -N.rate j * N.width j + -Real.pi := by
    rw [neg_mul,add_mul,div_mul_cancel₀ _ (N.positive j).ne']
    ring
  dsimp only
  rw [e,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.ofReal_neg Real.pi,
    neg_mul (Real.pi:ℂ) Complex.I,Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg,inv_one,mul_neg_one]

def SampleLimit (N : NormalSweep K E ρ) (L : Set X) (ξ : E) (θ : ℝ) (x y : ℂ) : Prop :=
  Tendsto (fun j => N.scale j * ‖sectionFourier K (N.frequency ξ θ j)‖) atTop (𝓝 ‖x‖) ∧
  Tendsto (fun j => N.scale j * ‖sectionFourier L (-(N.frequency ξ θ j))‖) atTop (𝓝 ‖y‖)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem SampleLimit.modulus {N : NormalSweep K E ρ} {ξ : E} {θ : ℝ} {x y : ℂ}
    (lim : SampleLimit N L ξ θ x y) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) : ‖x‖ = ‖y‖ := by
  have same (u : X) : ‖sectionFourier K u‖ = ‖sectionFourier L u‖ :=
    fourier_norm_of_product (exponential_product_of_covariogram hK hL eq) u
  apply tendsto_nhds_unique_of_eventuallyEq lim.1 lim.2
  filter_upwards with j
  rw [section_neg,Complex.norm_conj,same]

def piSample (N : NormalSweep K E ρ) (L : Set X) (ξ : E) (p q r s a b : ℂ) : Prop :=
  let z := ρ / (‖ρ‖:ℂ)
  SampleLimit N L ξ Real.pi (p*a+z*(q*conj b)) (s*b+z*(r*conj a))

def verticalRows (P Q R S : Set E) (ρ a b : ℂ) (ξ : E) : Prop :=
  EndRows ρ (fun u => sectionFourier P ((u:ℝ) • ξ))
    (fun u => sectionFourier Q ((u:ℝ) • ξ))
    (fun u => sectionFourier R (-((u:ℝ) • ξ)))
    (fun u => sectionFourier S (-((u:ℝ) • ξ))) (fun _ => a) (fun _ => b)

def sampleRows (N : NormalSweep K E ρ) (L : Set X) (P Q R S : Set E) (a b : ℂ) (ξ : E) : Prop :=
  piSample N L ξ (sectionFourier P ξ) (sectionFourier Q ξ)
    (sectionFourier R (-ξ)) (sectionFourier S (-ξ)) a b

theorem section_nonzero (hP : Body P) : sectionFourier P 0 ≠ 0 := by
  rw [section_zero]
  exact_mod_cast (vol_pos hP).ne'

private theorem rays_nonzero (hP : Body P) :
    ∀ᶠ ξ : E in 𝓝 0, ∀ u : I, sectionFourier P ((u:ℝ) • ξ) ≠ 0 := by
  have nz := ((section_analytic hP 0 (mem_univ _)).continuousAt).eventually_ne
    (section_nonzero hP)
  obtain ⟨δ,hd,sub⟩ := Metric.mem_nhds_iff.mp nz
  filter_upwards [Metric.ball_mem_nhds (0:E) hd] with ξ hξ u
  apply sub
  rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg u.2.1]
  rw [Metric.mem_ball,dist_zero_right] at hξ
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) u.2.2) hξ

/-- A vanishing second profile is already impossible at the initial zero. -/
theorem second_end_ne (hP : Body P) {ρ a b : ℂ} (ha : a ≠ 0)
    (rows : ∀ᶠ ξ in 𝓝 (0:E), verticalRows P Q R S ρ a b ξ) : b ≠ 0 :=
  (EndRows.leading rows.self_of_nhds (by simpa using section_nonzero hP) ha).2

theorem vertical_spectrum {N : NormalSweep K E ρ} (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (hP : Body P) (hQ : Body Q) (hS : Body S) {a b : ℂ} (ha : a ≠ 0)
    (rows : ∀ᶠ ξ in 𝓝 (0:E), verticalRows P Q R S ρ a b ξ)
    (samples : ∀ᶠ ξ in 𝓝 (0:E), sampleRows N L P Q R S a b ξ) :
    ‖a‖ = ‖b‖ ∧ volume.real P = volume.real S ∧ covariogram P = covariogram S := by
  apply local_spectrum hP hS ha
  let z := ρ / (‖ρ‖:ℂ)
  let F (ξ : E) := sectionFourier P ξ * a + z * (sectionFourier Q ξ * conj b)
  have cp := continuousOn_univ.mp (section_analytic hP).continuousOn
  have cq := continuousOn_univ.mp (section_analytic hQ).continuousOn
  have cf : Continuous F := (cp.mul continuous_const).add
    (continuous_const.mul (cq.mul continuous_const))
  have nz : F 0 ≠ 0 := by
    have e : sectionFourier P 0 * a = ρ * sectionFourier Q 0 * conj b := by
      simpa only [smul_zero] using (CommonRows.seed rows.self_of_nhds).1
    have pos : 1 + (‖ρ‖:ℂ)⁻¹ ≠ 0 := by
      exact_mod_cast (show (1:ℝ) + ‖ρ‖⁻¹ ≠ 0 by positivity)
    rw [show F 0 = sectionFourier P 0 * a * (1 + (‖ρ‖:ℂ)⁻¹) by
      unfold F z
      rw [e]
      ring]
    exact mul_ne_zero (mul_ne_zero (section_nonzero hP) ha) pos
  filter_upwards [rays_nonzero hP,rays_nonzero hQ,rows,samples,
    cf.continuousAt.eventually_ne nz] with ξ np nq h test live
  have c : Continuous (fun u : I => (u:ℝ) • ξ) := continuous_subtype_val.smul continuous_const
  have hb : b ≠ 0 := (EndRows.leading h (np 0) ha).2
  have target := EndRows.phase h
    (cp.comp c) (cq.comp c)
    continuous_const continuous_const np nq (fun _ => ha) (fun _ => hb) 1 (z := ρ / (‖ρ‖:ℂ))
  simp only [show ((1:I):ℝ) = 1 from rfl,one_smul] at target
  exact target live (SampleLimit.modulus test hK hL eq)

private theorem segment_norm (hP : Body P) (hQ : Body Q)
    {ξ : E} {a b : ℂ} (ha : a ≠ 0) (h : verticalRows P Q R S ρ a b ξ)
    (product : ∀ w, sectionFourier P w * sectionFourier Q (-w) =
      sectionFourier R w * sectionFourier S (-w))
    (np : ∀ u : I, sectionFourier P ((u:ℝ) • ξ) ≠ 0)
    (nq : ∀ u : I, sectionFourier Q ((u:ℝ) • ξ) ≠ 0) (u : I) :
    ‖sectionFourier P ((u:ℝ) • ξ) * a‖ = ‖sectionFourier S (-((u:ℝ) • ξ)) * b‖ := by
  have cp := continuousOn_univ.mp (section_analytic hP).continuousOn
  have cq := continuousOn_univ.mp (section_analytic hQ).continuousOn
  have c : Continuous (fun u : I => (u:ℝ) • ξ) := continuous_subtype_val.smul continuous_const
  have hb : b ≠ 0 := (EndRows.leading h (np 0) ha).2
  have det := EndRows.det h (cp.comp c) (cq.comp c)
    continuous_const continuous_const np nq (fun _ => ha) (fun _ => hb) u
  have nz := nq u
  simp only [section_neg] at det nz
  have flip := congrArg (fun z : ℂ => conj z) (product ((u:ℝ) • ξ)).symm
  simp only [section_neg,map_mul,starRingEnd_self_apply] at flip
  have sq : sectionFourier P ((u:ℝ) • ξ) * conj (sectionFourier P ((u:ℝ) • ξ)) * (‖a‖:ℂ)^2 =
      sectionFourier S ((u:ℝ) • ξ) * conj (sectionFourier S ((u:ℝ) • ξ)) * (‖b‖:ℂ)^2 := by
    apply mul_left_cancel₀ nz
    linear_combination sectionFourier S ((u:ℝ) • ξ) * det - sectionFourier P ((u:ℝ) • ξ) * (‖a‖:ℂ)^2 * flip
  rw [Complex.mul_conj',Complex.mul_conj'] at sq
  rw [section_neg,norm_mul,norm_mul,Complex.norm_conj]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow]
  exact_mod_cast sq

/-- The product obtained by tilting towards opposite contacts replaces the
additional Fourier sample at a half turn. -/
theorem vertical_spectrum_of_product (hP : Body P) (hQ : Body Q) (hS : Body S)
    {a b : ℂ} (ha : a ≠ 0)
    (rows : ∀ᶠ ξ in 𝓝 (0:E), verticalRows P Q R S ρ a b ξ)
    (product : ∀ ξ, sectionFourier P ξ * sectionFourier Q (-ξ) =
      sectionFourier R ξ * sectionFourier S (-ξ)) :
    ‖a‖ = ‖b‖ ∧ volume.real P = volume.real S ∧ covariogram P = covariogram S := by
  apply local_spectrum hP hS ha
  filter_upwards [rays_nonzero hP,rays_nonzero hQ,rows] with ξ np nq h
  simpa only [show ((1:I):ℝ) = 1 from rfl,one_smul] using
    segment_norm hP hQ ha h product np nq 1

/-- Each segment may use its own phase and its own profile coefficients.
At its origin the two section volumes fix the ratio of their moduli. -/
theorem vertical_spectrum_by_segments (hP : Body P) (hQ : Body Q) (hS : Body S)
    (rows : ∀ᶠ ξ in 𝓝 (0:E), ∃ ρ a b, a ≠ 0 ∧ verticalRows P Q R S ρ a b ξ)
    (product : ∀ ξ, sectionFourier P ξ * sectionFourier Q (-ξ) =
      sectionFourier R ξ * sectionFourier S (-ξ)) :
    volume.real P = volume.real S ∧ covariogram P = covariogram S := by
  suffices test : ∀ᶠ ξ in 𝓝 (0:E),
      ‖sectionFourier P ξ * sectionFourier S 0‖ =
      ‖sectionFourier S (-ξ) * sectionFourier P 0‖ from
    (local_spectrum hP hS (section_nonzero hS) test).2
  filter_upwards [rays_nonzero hP,rays_nonzero hQ,rows] with ξ np nq data
  obtain ⟨ρ,a,b,ha,h⟩ := data
  have seg := segment_norm hP hQ ha h product np nq
  have start := seg 0
  have stop := seg 1
  simp only [show ((0:I):ℝ) = 0 from rfl,zero_smul,neg_zero,norm_mul] at start
  simp only [show ((1:I):ℝ) = 1 from rfl,one_smul,norm_mul] at stop
  rw [norm_mul,norm_mul]
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr ha)
  linear_combination ‖sectionFourier S 0‖ * stop - ‖sectionFourier S (-ξ)‖ * start

end Matheron.Contact
