import Spectral

open MeasureTheory Set Metric Filter
open scoped FourierTransform RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L C : Set E}

/-! Localization of the inverses. We initially allow both families
to be supported anywhere in the same auxiliary body C. -/

variable {p q : E → E → ℝ}

/-- A nonzero mass strictly beyond a supporting hyperplane would grow
exponentially faster than the weighted estimate permits. -/
theorem localize_of_exponential_bound (hK : Body K) (hC : Body C)
    {f : E → ℝ} (hf : MemLp f 2 (volume.restrict C))
    (bound : ∀ v : E, ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t →
      (∫ u in C, Tilt (2 • (t • v)) u * f u ^ 2) ≤
        Real.exp (2*t * hK.support 0 v) * B) :
    ∀ᵐ u ∂(volume.restrict C), u ∉ K → f u = 0 := by
  let U := fun i : E × Set.Ioi (0 : ℝ) =>
    {u : E | hK.support 0 i.1 + i.2.val < ⟪u,i.1⟫}
  have op (i) : IsOpen (U i) := isOpen_lt continuous_const
    (continuous_id.inner continuous_const)
  have cut (i) : ∀ᵐ u ∂(volume.restrict C), u ∈ U i → f u = 0 := by
    rcases i with ⟨v,d⟩
    obtain ⟨B,hB⟩ := bound v
    let s := U (v,d)
    have ms : MeasurableSet s := (op _).measurableSet
    let g := s.indicator fun u => f u ^ 2
    have int : IntegrableOn g C volume :=
      ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf).indicator ms
    have gn : 0 ≤ g := indicator_nonneg fun u _ => sq_nonneg (f u)
    let I := ∫ u in C, g u
    have zero : I = 0 := by
      by_contra ne
      have pos : 0 < I := lt_of_le_of_ne (integral_nonneg gn) (Ne.symm ne)
      have hd : 0 < d.val := d.property
      obtain ⟨t, ht, large⟩ := exists_gt (max (0:ℝ) (B / I / d.val)) |>.imp
        (fun _ hw => max_lt_iff.mp hw)
      have big := (div_lt_iff₀ hd).mp large
      have bigger : B < Real.exp (2*t*d.val) * I := by
        apply (div_lt_iff₀ pos).mp
        linarith only [big, mul_pos ht hd, Real.add_one_le_exp (2*t*d.val)]
      have le : Real.exp (2*t*(hK.support 0 v + d.val)) * I ≤
          Real.exp (2*t*hK.support 0 v) * B := by
        refine le_trans ?_ (hB t ht.le)
        unfold I
        rw [← integral_const_mul]
        apply setIntegral_mono_on (int.const_mul _) (Weighted.tilt_sq hC hf _)
          hC.compact.measurableSet
        intro u _
        by_cases hu : u ∈ s
        · change hK.support 0 v + d.val < ⟪u,v⟫ at hu
          rw [show g u = f u ^ 2 from indicator_of_mem hu _, Tilt, two_smul, inner_add_left,
            real_inner_smul_left, real_inner_comm u v]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          apply Real.exp_le_exp.mpr
          linarith only [mul_le_mul_of_nonneg_left hu.le ht.le]
        · rw [show g u = 0 from indicator_of_notMem hu _, mul_zero]
          exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      rw [mul_add, Real.exp_add, mul_assoc] at le
      exact bigger.not_ge ((mul_le_mul_iff_right₀ (Real.exp_pos _)).mp le)
    have ez := (integral_eq_zero_iff_of_nonneg gn int).mp zero
    filter_upwards [ez] with u hu h
    change g u = 0 at hu
    rw [show g u = f u ^ 2 from indicator_of_mem h _] at hu
    exact sq_eq_zero_iff.mp hu
  obtain ⟨T, count, cover⟩ := TopologicalSpace.isOpen_iUnion_countable U op
  have all : ∀ᵐ u ∂(volume.restrict C), ∀ i ∈ T, u ∈ U i → f u = 0 :=
    (ae_ball_iff count).mpr (fun i _ => cut i)
  filter_upwards [all] with u hu out
  have outside : ¬ ∀ v : E, ⟪u,v⟫ ≤ hK.support 0 v := fun h => out (hK.mem_of_le_support h)
  obtain ⟨v, hv⟩ := not_forall.mp outside
  have existsU : u ∈ ⋃ i, U i := by
    have lt := lt_of_not_ge hv
    refine mem_iUnion.mpr ⟨(v, ⟨(⟪u,v⟫ - hK.support 0 v)/2, half_pos (sub_pos.mpr lt)⟩), ?_⟩
    change hK.support 0 v + (⟪u,v⟫ - hK.support 0 v)/2 < ⟪u,v⟫
    linarith
  rw [← cover] at existsU
  obtain ⟨i, hi, hui⟩ := mem_iUnion₂.mp existsU
  exact hu i hi hui


/-- Only the zero shift needs a prescribed support. At all other
shifts the weighted identity on the coarse domain C forces it. -/
theorem WeightIdentity.localize (hK : Body K) (hC : Body C)
    (hp : ∀ w, MemLp (p w) 2 (volume.restrict C))
    (hq : ∀ w, MemLp (q w) 2 (volume.restrict C))
    (weight : WeightIdentity C C p q)
    (zero : ∀ u ∈ C, u ∉ K → p 0 u = 0) (w : E) :
    ∀ᵐ u ∂(volume.restrict C), u ∉ K → p w u = 0 := by
  obtain ⟨R, bound⟩ := hC.compact.exists_bound_of_continuousOn
    (f := Tilt (2 • w)) (Real.continuous_exp.comp (innerSL ℝ (2 • w)).continuous).continuousOn
  obtain ⟨a, ha⟩ := hC.full.mono interior_subset
  have pos : 0 ≤ R := (norm_nonneg _).trans (bound a ha)
  have sq (x) : IntegrableOn (fun u => q x u ^ 2) C volume :=
    (memLp_two_iff_integrable_sq (hq x).aestronglyMeasurable).mp (hq x)
  have sp : IntegrableOn (fun u => p 0 u ^ 2) C volume :=
    (memLp_two_iff_integrable_sq (hp 0).aestronglyMeasurable).mp (hp 0)
  apply localize_of_exponential_bound hK hC (hp w)
  intro v
  refine ⟨R * ∫ u in C, p 0 u ^ 2, fun t ht => ?_⟩
  have eq := weight (t • v) 0
  simp only [smul_zero, Tilt, inner_zero_left, Real.exp_zero, one_mul] at eq
  rw [weight, mul_left_comm (Real.exp _)]
  refine le_trans (b := R * ∫ u in C, q (t • v) u ^ 2) ?_ ?_
  · rw [← integral_const_mul]
    apply setIntegral_mono_on (Weighted.tilt_sq hC (hq _) _) ((sq _).const_mul _)
      hC.compact.measurableSet
    exact fun u hu => mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (bound u hu)) (sq_nonneg _)
  · apply mul_le_mul_of_nonneg_left _ pos
    rw [← eq, ← integral_const_mul]
    apply setIntegral_mono_on (Weighted.tilt_sq hC (hp 0) _) (sp.const_mul _)
      hC.compact.measurableSet
    intro u hu
    by_cases inside : u ∈ K
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply Real.exp_le_exp.mpr
      have hh := hK.le_support 0 v inside
      rw [sub_zero] at hh
      change ⟪v,u⟫ ≤ hK.support 0 v at hh
      rw [two_smul, inner_add_left, real_inner_smul_left]
      linarith only [mul_le_mul_of_nonneg_left hh ht]
    · simp [zero u hu inside]

/-- Passing to the true body does not change any tilted transform. -/
theorem fourier_restrict (hC : Body C) (sub : K ⊆ C) {f : E → ℝ}
    (loc : ∀ᵐ u ∂(volume.restrict C), u ∉ K → f u = 0) (x ξ : E) :
    𝓕 (tilted K f x) ξ = 𝓕 (tilted C f x) ξ := by
  rw [Real.fourier_eq', Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hC.compact.measurableSet).mp loc] with u hu
  by_cases hk : u ∈ K
  · simp [tilted, hk, sub hk]
  by_cases hc : u ∈ C
  · simp [tilted, hk, hc, hu hc hk]
  · simp [tilted, hk, hc]

end Matheron
