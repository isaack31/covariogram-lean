import FrequencyPath

/-! Orient either factor as the common divisor of the transforms of K
and of the reflected partner. The normalization at zero is preserved. -/
open Set MeasureTheory Filter
open scoped Pointwise ComplexConjugate
noncomputable section
namespace Matheron.Liu

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K L : Set X} {f g : (X →L[ℝ] ℂ) → ℂ}

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem reflected_body (hL : Body L) : Body (-L) := by
  obtain ⟨x,hx⟩ := hL.full
  refine ⟨hL.convex.neg,hL.compact.neg,-x,mem_interior_iff_mem_nhds.mpr ?_⟩
  exact continuous_neg.continuousAt.preimage_mem_nhds
    (by simpa only [neg_neg] using mem_interior_iff_mem_nhds.mp hx)

theorem Factorization.exchange (h : Factorization K L f g) (hL : Body L) :
    Factorization K (-L) (fun v => g v * (g 0)⁻¹) (fun v => f v * g 0) := by
  have val : g 0 = (volume.real L : ℂ) := by
    simpa [exponentialTransform,Complex.real_smul,h.unit] using (h.right 0).symm
  have nz : g 0 ≠ 0 := by
    rw [val]
    exact Complex.ofReal_ne_zero.mpr (vol_pos hL).ne'
  have scale {F : (X →L[ℝ] ℂ) → ℂ} (ht : FiniteType F) (c : ℂ) :
      FiniteType (fun v => F v * c) := by
    obtain ⟨A,R,pa,pr,b⟩ := ht
    refine ⟨A*‖c‖,R,mul_nonneg pa (norm_nonneg _),pr,fun v => ?_⟩
    rw [norm_mul,mul_right_comm A]
    exact mul_le_mul_of_nonneg_right (b v) (norm_nonneg _)
  have neg (v : X →L[ℝ] ℂ) : exponentialTransform (-L) v = exponentialTransform L (-v) := by
    rw [exponentialTransform,exponentialTransform,← integral_indicator hL.compact.neg.measurableSet,
      ← integral_indicator hL.compact.measurableSet,← integral_neg_eq_self (L.indicator _) volume]
    apply integral_congr_ae
    filter_upwards with p
    have e : p ∈ -L ↔ -p ∈ L := Iff.rfl
    by_cases hp : -p ∈ L <;> simp [e,hp]
  refine ⟨h.analyticB.mul analyticOnNhd_const,h.analyticA.mul analyticOnNhd_const,
    scale h.typeB _,scale h.typeA _,?_,?_,mul_inv_cancel₀ nz,?_,?_⟩
  · intro v
    rw [h.hermitianB,map_mul,map_inv₀,val,Complex.conj_ofReal]
  · intro v
    rw [h.hermitianA,map_mul,val,Complex.conj_ofReal]
  · intro v
    rw [h.left,mul_mul_mul_comm,inv_mul_cancel₀ nz,mul_one,mul_comm]
  · intro v
    rw [neg,h.right,neg_neg,mul_mul_mul_comm,inv_mul_cancel₀ nz,mul_one,mul_comm]

end Matheron.Liu
