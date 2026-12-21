import TransformConverse
import CommonGerm
import ContactHarmonics

/-! A local proportionality of Fourier moduli of two bodies already
determines the weights, volumes and covariograms. -/
open Set Filter MeasureTheory Matheron.Liu
open scoped FourierTransform ComplexConjugate Topology
noncomputable section
namespace Matheron.Contact
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K L : Set E}

def sectionFourier (K : Set E) (ξ : E) := exponentialTransform K (point ξ 0)

theorem section_zero (K : Set E) : sectionFourier K 0 = (volume.real K : ℂ) := by
  simp [sectionFourier,point_zero,exponentialTransform,Complex.real_smul]

theorem section_analytic (hK : Body K) : AnalyticOnNhd ℝ (sectionFourier K) univ := by
  intro ξ _
  have f : AnalyticAt ℝ (fun x : E => point x 0) ξ := by
    let z := -2 * (Real.pi : ℂ) * Complex.I
    let T : E →L[ℝ] (E →L[ℝ] ℂ) := z • axis
    exact analyticAt_const.add (T.analyticAt ξ)
  exact ((transform_entire hK _ (mem_univ _)).restrictScalars (𝕜 := ℝ)).comp f

theorem section_neg (K : Set E) (ξ : E) : sectionFourier K (-ξ) = conj (sectionFourier K ξ) :=
  Exit.fourier_conj K ξ

private theorem weighted_analytic (hK : Body K) (c : ℂ) :
    AnalyticOnNhd ℝ (fun ξ => ((‖c‖ ^ 2 * ‖sectionFourier K ξ‖ ^ 2 : ℝ) : ℂ)) univ := by
  have id (ξ : E) : ((‖sectionFourier K ξ‖ ^ 2 : ℝ) : ℂ) =
      sectionFourier K ξ * sectionFourier K (-ξ) := by
    unfold sectionFourier
    rw [← Exit.product_sq K ξ,← point_reflect,neg_zero]
  simp_rw [Complex.ofReal_mul,id]
  intro ξ h
  exact analyticAt_const.mul ((section_analytic hK ξ h).mul
    ((section_analytic hK (-ξ) (mem_univ _)).comp analyticAt_id.neg))

private theorem weighted_energy (hK : Body K) (c : ℂ) :
    (∫ x, ‖(c • tilted K (fun _ => 1) 0) x‖ ^ 2) = ‖c‖ ^ 2 * volume.real K := by
  rw [mul_comm,← smul_eq_mul,← integral_indicator_const _ hK.compact.measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ K <;> simp [hx,tilted,Tilt]

/-- The factor on the right may be reflected, as occurs for the
translated reflection of the second body. -/
theorem local_spectrum (hK : Body K) (hL : Body L) {a b : ℂ} (ha : a ≠ 0)
    (test : ∀ᶠ ξ : E in 𝓝 0, ‖sectionFourier K ξ * a‖ = ‖sectionFourier L (-ξ) * b‖) :
    ‖a‖ = ‖b‖ ∧ volume.real K = volume.real L ∧ covariogram K = covariogram L := by
  have eq : (fun ξ => ((‖a‖ ^ 2 * ‖sectionFourier K ξ‖ ^ 2 : ℝ) : ℂ)) =ᶠ[𝓝 (0:E)]
      fun ξ => ((‖b‖ ^ 2 * ‖sectionFourier L ξ‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [test] with ξ e
    rw [section_neg,norm_mul,norm_mul,Complex.norm_conj,mul_comm,mul_comm _ ‖b‖] at e
    rw [← mul_pow,← mul_pow,e]
  have sq (ξ : E) : ‖a‖ ^ 2 * ‖sectionFourier K ξ‖ ^ 2 =
      ‖b‖ ^ 2 * ‖sectionFourier L ξ‖ ^ 2 :=
    Complex.ofReal_injective (congrFun
      ((weighted_analytic hK a).eq_of_eventuallyEq (weighted_analytic hL b) eq) ξ)
  have lp {P : Set E} (h : Body P) : Integrable (tilted P (fun _ => 1) 0) ∧
      MemLp (tilted P (fun _ => 1) 0) 2 := by
    let : IsFiniteMeasure (volume.restrict P) :=
      isFiniteMeasure_restrict.mpr h.compact.measure_lt_top.ne
    exact tilted_Lp h (memLp_const (1:ℝ)) 0
  obtain ⟨i,m⟩ := lp hK
  obtain ⟨j,n⟩ := lp hL
  have scale (c : ℂ) (f : E → ℂ) (ξ : E) : 𝓕 (c • f) ξ = c * 𝓕 f ξ := by
    rw [Real.fourier_eq',Real.fourier_eq',← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have mass := equal_energy (i.smul a) (m.const_smul a) (j.smul b) (n.const_smul b) (by
    intro ξ
    rw [scale,scale,transform_point hK,transform_point hL,norm_mul,norm_mul]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow]
    exact sq ξ)
  rw [weighted_energy hK,weighted_energy hL] at mass
  obtain ⟨weights,vol,moduli⟩ := balanced_weights
    (A := fun ξ => ‖sectionFourier K ξ‖ ^ 2) (D := fun ξ => ‖sectionFourier L ξ‖ ^ 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)) (vol_pos hK) (vol_pos hL)
    (by simp [section_zero,Real.norm_of_nonneg measureReal_nonneg])
    (by simp [section_zero,Real.norm_of_nonneg measureReal_nonneg]) sq mass
  refine ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp weights,vol,?_⟩
  exact covariogram_of_fourier hK hL (fun ξ =>
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (congrFun moduli ξ))

end Matheron.Contact
