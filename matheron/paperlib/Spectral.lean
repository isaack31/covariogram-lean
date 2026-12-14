import Shifts
import TauCeti.Analysis.Fourier.LpSpace

open MeasureTheory Set Metric Filter
open scoped FourierTransform RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}

/-! Fourier input before the real moment estimates. We use mathlib's
Fourier normalization exp(−2πi⟪ξ,u⟫). In the second variable a real
tilt x stands for the exponential weight exp(⟪x,u⟫). -/

/-- Zero extension of the tilted, real inverse transform. -/
def tilted (K : Set E) (p : E → ℝ) (x : E) : E → ℂ :=
  K.indicator (fun u => (↑(Tilt x u * p u) : ℂ))

namespace Weighted

/-- Multiplication by a fixed exponential is bounded on a compact body. -/
theorem tilt_mul (hK : Body K) {f : E → ℝ} (m : MemLp f 2 (volume.restrict K)) (x : E) :
    MemLp (fun y => Tilt x y * f y) 2 (volume.restrict K) := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.compact.measure_lt_top.ne
  have ct : Continuous (Tilt x) := Real.continuous_exp.comp (innerSL ℝ x).continuous
  obtain ⟨R,hr⟩ := hK.compact.exists_bound_of_continuousOn ct.continuousOn
  have b : MemLp (Tilt x) ∞ (volume.restrict K) := MemLp.of_bound
    ct.aestronglyMeasurable R ((ae_restrict_mem hK.compact.measurableSet).mono hr)
  exact b.fun_mul (r := 2) m

theorem tilt_sq (hK : Body K) {f : E → ℝ} (m : MemLp f 2 (volume.restrict K)) (x : E) :
    IntegrableOn (fun y => Tilt x y * f y ^ 2) K volume := by
  have h := (tilt_mul hK m x).integrable_mul m
  simpa only [IntegrableOn, Pi.mul_def, pow_two, mul_assoc] using h

end Weighted

theorem tilted_Lp (hK : Body K) {p : E → ℝ} (hp : MemLp p 2 (volume.restrict K))
    (x : E) : Integrable (tilted K p x) ∧ MemLp (tilted K p x) 2 := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.compact.measure_lt_top.ne
  have f : MemLp (fun u => (↑(Tilt x u * p u) : ℂ)) 2 (volume.restrict K) :=
    (Weighted.tilt_mul hK hp x).ofReal
  exact ⟨(integrable_indicator_iff hK.compact.measurableSet).mpr
    (f.integrable (by norm_num)), (memLp_indicator_iff_restrict
      hK.compact.measurableSet.nullMeasurableSet).mpr f⟩

private theorem tilted_sq (hK : Body K) (p : E → ℝ) (x : E) :
    (∫ u, ‖tilted K p x u‖ ^ 2) = ∫ u in K, Tilt (2 • x) u * p u ^ 2 := by
  rw [← integral_indicator hK.compact.measurableSet]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : u ∈ K
  · rw [tilted, indicator_of_mem hu, indicator_of_mem hu, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, mul_pow, Tilt, Tilt, two_smul, inner_add_left, Real.exp_add, pow_two]
  · simp [tilted, hu]

private theorem integral_sq_norm {f : E → ℂ} (h : MemLp f 2) :
    (∫ u, ‖f u‖ ^ 2) = (eLpNorm f 2 volume).toReal ^ 2 := by
  let F := h.toLp f
  calc
    _ = ∫ u, ⟪F u, F u⟫ := by
      apply integral_congr_ae
      filter_upwards [h.coeFn_toLp] with u hu
      rw [real_inner_self_eq_norm_sq, show F u = f u from hu]
    _ = ‖F‖ ^ 2 := by rw [← L2.inner_def, real_inner_self_eq_norm_sq]
    _ = _ := by rw [Lp.norm_def, eLpNorm_congr_ae h.coeFn_toLp]

/-- Plancherel in the form shared by weights and translated exit tests. -/
theorem equal_energy {f g : E → ℂ} (fp : Integrable f) (sp : MemLp f 2)
    (fq : Integrable g) (sq : MemLp g 2)
    (modulus : ∀ ξ, ‖𝓕 f ξ‖ = ‖𝓕 g ξ‖) :
    (∫ u, ‖f u‖ ^ 2) = ∫ u, ‖g u‖ ^ 2 := by
  have same : eLpNorm (𝓕 f) 2 volume =
      eLpNorm (𝓕 g) 2 volume :=
    eLpNorm_congr_norm_ae fp.continuous_fourier.aestronglyMeasurable
      fq.continuous_fourier.aestronglyMeasurable
      (Eventually.of_forall modulus)
  rw [fp.eLpNorm_fourier_two_eq sp, fq.eLpNorm_fourier_two_eq sq] at same
  rw [integral_sq_norm sp, integral_sq_norm sq, same]

/-- Equality of Fourier moduli for the two tilted functions implies the
weighted quadratic identity, without differentiating either inverse. -/
theorem weight_of_modulus (hK : Body K) (hL : Body L)
    {p q : E → E → ℝ} (hp : ∀ w, MemLp (p w) 2 (volume.restrict K))
    (hq : ∀ x, MemLp (q x) 2 (volume.restrict L))
    (modulus : ∀ x w ξ, ‖𝓕 (tilted K (p w) x) ξ‖ = ‖𝓕 (tilted L (q x) w) ξ‖) :
    WeightIdentity K L p q := by
  intro x w
  obtain ⟨fp, sp⟩ := tilted_Lp hK (hp w) x
  obtain ⟨fq, sq⟩ := tilted_Lp hL (hq x) w
  rw [← tilted_sq hK, ← tilted_sq hL]
  exact equal_energy fp sp fq sq (modulus x w)

/-- The first moment is the value at zero frequency. -/
theorem fourier_tilted_zero (hK : Body K) (p : E → ℝ) (x : E) :
    𝓕 (tilted K p x) 0 = (↑(∫ u in K, Tilt x u * p u) : ℂ) := by
  rw [Real.fourier_eq']
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_smul]
  rw [tilted, integral_indicator hK.compact.measurableSet, integral_complex_ofReal]


/-- The factor on the second body is evaluated at the negative complex
argument, so both the frequency and the real tilt change sign. -/
def reverseFactor (β : E → E → ℂ) (ξ x : E) := β (-ξ) (-x)

/-- Fourier representation with support restricted to K. At zero shift
the inverse is chosen to be one on K. No moment formula is assumed. -/
structure FourierFamily (K : Set E) (α β : E → E → ℂ) (p : E → E → ℝ) : Prop where
  zero : ∀ u ∈ K, p 0 u = 1
  square : ∀ w, MemLp (p w) 2 (volume.restrict K)
  formula : ∀ x w ξ, 𝓕 (tilted K (p w) x) ξ = α ξ (x + w) * β ξ (x - w)

variable {A B : C(E, ℝ)} {α β : E → E → ℂ} {p q : E → E → ℝ}

theorem FourierFamily.shifts (hK : Body K) (h : FourierFamily K α β p)
    (a : ∀ x, α 0 x = ↑(Real.exp (A x))) (b : ∀ x, β 0 x = ↑(Real.exp (B x))) :
    ShiftFamily K A B p := by
  refine ⟨h.zero, ?_, ?_⟩
  · intro x w
    apply Complex.ofReal_injective
    rw [← fourier_tilted_zero hK, h.formula, a, b, Real.exp_add, Complex.ofReal_mul]
  · intro w
    exact (memLp_two_iff_integrable_sq (h.square w).aestronglyMeasurable).mp (h.square w)

/-- Moduli agree under interchange of tilt and shift because the
second factor has Hermitian symmetry. -/
theorem FourierFamily.modulus
    (k : FourierFamily K α β p) (l : FourierFamily L α (reverseFactor β) q)
    (herm : ∀ ξ x, β (-ξ) x = starRingEnd ℂ (β ξ x)) (x w ξ : E) :
    ‖𝓕 (tilted K (p w) x) ξ‖ = ‖𝓕 (tilted L (q x) w) ξ‖ := by
  rw [k.formula, l.formula, reverseFactor, neg_sub, herm, add_comm w x,
    norm_mul, norm_mul, Complex.norm_conj]

theorem FourierFamily.weight (hK : Body K) (hL : Body L)
    (k : FourierFamily K α β p) (l : FourierFamily L α (reverseFactor β) q)
    (herm : ∀ ξ x, β (-ξ) x = starRingEnd ℂ (β ξ x)) : WeightIdentity K L p q :=
  weight_of_modulus hK hL k.square l.square (k.modulus l herm)

/-- The remaining Fourier construction. A and B record the real
logarithms, so positivity at zero frequency is explicit in the type. -/
structure FourierPair (K L : Set E) (A B : C(E, ℝ)) : Prop where
  smoothA : ContDiff ℝ 1 A
  smoothB : ContDiff ℝ 1 B
  factors : ∃ (α β : E → E → ℂ) (p q : E → E → ℝ),
    (∀ x, α 0 x = ↑(Real.exp (A x))) ∧ (∀ x, β 0 x = ↑(Real.exp (B x))) ∧
    (∀ ξ x, β (-ξ) x = starRingEnd ℂ (β ξ x)) ∧
    FourierFamily K α β p ∧ FourierFamily L α (reverseFactor β) q

theorem FourierPair.shifts (hK : Body K) (hL : Body L) (h : FourierPair K L A B) :
    ShiftPair K L A B := by
  obtain ⟨α, β, p, q, a, b, herm, k, l⟩ := h.factors
  refine ⟨h.smoothA, h.smoothB, p, q, k.shifts hK a b, l.shifts hL a ?_,
    k.weight hK hL l herm⟩
  intro x
  rw [reverseFactor, neg_zero, b, reflect_apply]

end Matheron
