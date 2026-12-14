import SquareProfile

/-! The two readings of a quadratic relation: its value at zero frequency
and the value at zero of the inverse Fourier transform. -/
open Set MeasureTheory Filter
open scoped FourierTransform ComplexConjugate Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Fibre.Modes.Profile

variable (P : Profile)

def power (n : ℕ) (x : Base) : ℂ := (P.r x : ℂ) ^ n
def moment (n : ℕ) := horizontal P.D (P.power n)

theorem powerLp (n : ℕ) : MemLp (P.power n) 2 (volume.restrict P.D) := by
  let : IsFiniteMeasure (volume.restrict P.D) := ⟨by simpa using P.k.measure_lt_top⟩
  obtain ⟨S,hS,b⟩ := P.bounded
  have h : Continuous (fun x : Base => (x.2 : ℂ)^n) := by fun_prop
  obtain ⟨C,j⟩ := hS.exists_bound_of_continuousOn h.continuousOn
  exact MemLp.of_bound (h.measurable.comp P.meas).aestronglyMeasurable C
    ((ae_restrict_mem P.k.measurableSet).mono fun x hx => j _ (b x hx))

theorem powerInt (n : ℕ) : IntegrableOn (P.power n) P.D := by
  let : IsFiniteMeasure (volume.restrict P.D) := ⟨by simpa using P.k.measure_lt_top⟩
  exact (P.powerLp n).integrable (by norm_num)

theorem entire_moment (n : ℕ) : AnalyticOnNhd ℂ (P.moment n) univ :=
  entire_horizontal P.k (P.powerInt n)

theorem mass (n : ℕ) : P.moment n 0 = ∫ x in P.D, P.power n x := by
  simp [moment,horizontal]

abbrev EuclideanBase := WithLp 2 Base
private abbrev e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ

private def density (n : ℕ) (w : EuclideanBase) := P.D.indicator (P.power n) (e w)

private theorem densLp (n : ℕ) : MemLp (P.density n) 2 := by
  have pres := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ ℝ
  exact ((memLp_indicator_iff_restrict P.k.measurableSet.nullMeasurableSet).mpr
    (P.powerLp n)).comp_measurePreserving pres

def imaginary (ξ : EuclideanBase) : Test := (Liu.point ξ 0).comp e.symm.toContinuousLinearMap

private theorem phase (ξ w : EuclideanBase) :
    imaginary ξ (e w) = ↑(-2 * Real.pi * ⟪w,ξ⟫) * Complex.I := by
  change Liu.point ξ 0 (e.symm (e w)) = _
  rw [e.symm_apply_apply,Liu.point_apply,inner_zero_left,real_inner_comm ξ w]
  push_cast
  ring

private theorem integral_density (n : ℕ) (f : Test) :
    P.moment n f = ∫ w : EuclideanBase, Complex.exp (f (e w)) * P.density n w := by
  have pres := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ ℝ
  rw [moment,horizontal,← integral_indicator P.k.measurableSet,← pres.integral_comp']
  apply integral_congr_ae
  filter_upwards with w
  change P.D.indicator (fun y => Complex.exp (f y) * P.power n y) (e w) = _
  unfold density
  by_cases hw : e w ∈ P.D
  · rw [indicator_of_mem hw,indicator_of_mem hw]
  · rw [indicator_of_notMem hw,indicator_of_notMem hw,mul_zero]

private theorem transform (n : ℕ) (ξ : EuclideanBase) :
    𝓕 (P.density n) ξ = P.moment n (imaginary ξ) := by
  rw [P.integral_density, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with w
  rw [phase]
  simp

private theorem conjugate (n : ℕ) (ξ : EuclideanBase) :
    conj (P.moment n (imaginary ξ)) = P.moment n (-imaginary ξ) := by
  unfold moment horizontal
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  obtain ⟨w,rfl⟩ := e.surjective x
  rw [map_mul,← Complex.exp_conj,neg_apply,phase]
  simp [power,map_ofNat]

private def vec (n : ℕ) : Lp ℂ 2 (volume : Measure EuclideanBase) := (P.densLp n).toLp (P.density n)

set_option maxHeartbeats 600000 in
private theorem freq (n : ℕ) :
    (fun ξ => 𝓕 (P.vec n) ξ) =ᵐ[volume] fun ξ => P.moment n (imaginary ξ) := by
  have pres := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ ℝ
  have i : Integrable (P.density n) := pres.integrable_comp_of_integrable
    ((P.powerInt n).integrable_indicator P.k.measurableSet)
  exact (i.coeFn_fourier_toLp (P.densLp n)).trans (Eventually.of_forall (P.transform n))

private theorem scalar (m n : ℕ) :
    inner ℂ (P.vec n) (P.vec m) = P.moment (m+n) 0 := by
  have pres := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ ℝ
  rw [L2.inner_def, mass,← integral_indicator P.k.measurableSet,← pres.integral_comp']
  apply integral_congr_ae
  filter_upwards [(P.densLp n).coeFn_toLp, (P.densLp m).coeFn_toLp] with w hn hm
  change inner ℂ ((P.densLp n).toLp _ w) ((P.densLp m).toLp _ w) =
    P.D.indicator (P.power (m+n)) (e w)
  rw [hn,hm,RCLike.inner_apply]
  unfold density
  by_cases hw : e w ∈ P.D
  · rw [indicator_of_mem hw,indicator_of_mem hw,indicator_of_mem hw]
    simp [power,pow_add]
  · rw [indicator_of_notMem hw,indicator_of_notMem hw,indicator_of_notMem hw]; simp

def spectrum (m n : ℕ) (ξ : EuclideanBase) :=
  P.moment m (imaginary ξ) * P.moment n (-imaginary ξ)

theorem parseval (m n : ℕ) :
    Integrable (P.spectrum m n) ∧ (∫ ξ, P.spectrum m n ξ) = P.moment (m+n) 0 := by
  have q : (fun ξ => inner ℂ (𝓕 (P.vec n) ξ) (𝓕 (P.vec m) ξ)) =ᵐ[volume]
      P.spectrum m n := by
    filter_upwards [P.freq n,P.freq m] with ξ hn hm
    simp only [spectrum,RCLike.inner_apply,hn,hm,P.conjugate]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) _ _).congr q,?_⟩
  rw [← integral_congr_ae q,← L2.inner_def,Lp.inner_fourier_eq,P.scalar]

theorem injective_powers (v : Varies P.D P.r) {a b c : ℂ}
    (h : ∀ f, a * P.moment 2 f + b * P.moment 1 f + c * P.moment 0 f = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have q := full_powers P.k ⟨P.powerInt 2,P.powerInt 1,P.powerInt 0⟩ P.cr v
  have u : (a,b,c) = (0 : Triple) := by
    by_contra hn
    obtain ⟨f,hf⟩ := (q (a,b,c) hn).2
    exact hf (h f)
  simpa only [show (0 : Triple) = (0,0,0) from rfl,Prod.mk.injEq] using u

theorem mass_ne (v : Varies P.D P.r) : P.moment 0 0 ≠ 0 := by
  obtain ⟨x,hx,_⟩ := v
  have h : 0 < volume P.D :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume ⟨x,hx⟩) (measure_mono interior_subset)
  have hp := ENNReal.toReal_pos h.ne' P.k.measure_lt_top.ne
  simpa [mass,power,Measure.real] using (Complex.ofReal_ne_zero.mpr hp.ne')

/-- Equality in the variance test would make the first density proportional
to the zeroth in L², contradicting full horizontal rank. -/
theorem variance (v : Varies P.D P.r) :
    P.moment 2 0 * P.moment 0 0 ≠ P.moment 1 0 * P.moment 1 0 := by
  intro h
  let a := P.moment 0 0
  let b := P.moment 1 0
  let d := a • P.vec 1 - b • P.vec 0
  have z (n : ℕ) : inner ℂ (P.vec n) d =
      a * P.moment (1+n) 0 - b * P.moment (0+n) 0 := by
    unfold d
    rw [inner_sub_right,inner_smul_right,inner_smul_right,P.scalar,P.scalar]
  have z₀ : inner ℂ (P.vec 0) d = 0 := by rw [z]; dsimp [a,b]; ring
  have z₁ : inner ℂ (P.vec 1) d = 0 := by rw [z]; dsimp [a,b]; linear_combination h
  have eq : a • P.vec 1 = b • P.vec 0 := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    change inner ℂ (a • P.vec 1 - b • P.vec 0) d = 0
    rw [inner_sub_left,inner_smul_left,inner_smul_left,z₀,z₁,mul_zero,mul_zero,sub_zero]
  have ae : (fun w => a * P.density 1 w) =ᵐ[volume] fun w => b * P.density 0 w := by
    have r := Lp.coeFn_smul a (P.vec 1)
    rw [eq] at r
    filter_upwards [r,Lp.coeFn_smul b (P.vec 0),(P.densLp 1).coeFn_toLp,
      (P.densLp 0).coeFn_toLp] with w u₁ u₀ v₁ v₀
    simpa only [Pi.smul_apply, smul_eq_mul, vec, v₁, v₀] using u₁.symm.trans u₀
  apply P.mass_ne v
  refine (P.injective_powers v (a := 0) (b := a) (c := -b) ?_).2.1
  intro f
  rw [zero_mul,zero_add,neg_mul,← sub_eq_add_neg,sub_eq_zero,
    integral_density,integral_density,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae] with w hw
  change a * P.density 1 w = b * P.density 0 w at hw
  rw [mul_left_comm a,hw,mul_left_comm b]

end Matheron.Fibre.Modes.Profile
