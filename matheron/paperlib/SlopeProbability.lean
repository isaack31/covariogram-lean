import LevelMass

/-! Restricting to a compact chart and normalizing preserves the
outer measure estimates, even for sets of nonmeasurable witnesses. -/
open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace Matheron.Contact

theorem slope_probability {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {F : Set X} (k : IsCompact F) (pos : μ F ≠ 0)
    (atom : ∀ u ∈ F, μ {u} = 0) (x : X → ℝ) (cont : ContinuousOn x F)
    (loc : ℂ → X) (inv : ∀ u ∈ F, loc (x u) = u)
    (d : ∀ u ∈ F, ∀ w : ℂ, dist u (loc w) ≤ |x u - w.re|) :
    ∃ (σ : Measure ℂ) (c D : ℝ), IsProbabilityMeasure σ ∧ NullSingletonClass σ ∧
      (∀ᵐ z ∂σ, ‖z‖ ≤ D) ∧ (∀ᵐ z ∂σ, loc z ∈ F ∧ (x (loc z) : ℂ) = z) ∧
      Nonempty (SlopeMeasure μ σ loc c) := by
  let : CompactSpace F := isCompact_iff_compactSpace.mp k
  let φ : F → ℂ := fun u => (x u : ℂ)
  have hc : Continuous φ := Complex.continuous_ofReal.comp
    (continuousOn_iff_continuous_domRestrict.mp cont)
  have inj : Function.Injective φ := by
    intro u v h
    exact Subtype.ext ((inv u u.property).symm.trans ((congrArg loc h).trans (inv v v.property)))
  have emb := (hc.isClosedEmbedding inj).measurableEmbedding
  let ν := μ.comap (Subtype.val : F → X)
  let σ := (μ F)⁻¹ • ν.map φ
  have eq (A : Set ℂ) : σ A = (μ F)⁻¹ * μ {u | u ∈ F ∧ (x u : ℂ) ∈ A} := by
    unfold σ ν
    rw [smul_apply, smul_eq_mul,emb.map_apply,
      (MeasurableEmbedding.subtype_coe k.measurableSet).comap_apply]
    congr 2
    ext u
    simp [φ, and_comm]
  have support (P : ℂ → Prop) (h : ∀ u ∈ F, P (x u)) : ∀ᵐ z ∂σ, P z := by
    rw [ae_iff,eq]
    have empty : {u | u ∈ F ∧ ¬ P (x u)} = ∅ :=
      eq_empty_of_forall_notMem fun u hu => hu.2 (h u hu.1)
    simp only [mem_ofPred_eq,empty,measure_empty,mul_zero]
  obtain ⟨D,bound⟩ := k.exists_bound_of_continuousOn cont
  refine ⟨σ,((μ F)⁻¹).toReal,D,⟨?_⟩,⟨?_⟩,support _ ?_,support _ ?_,
    ⟨⟨F,x,ENNReal.toReal_nonneg,inv,d,?_⟩⟩⟩
  · rw [eq]
    simpa using ENNReal.inv_mul_cancel pos (measure_ne_top μ F)
  · intro z
    rw [eq]
    suffices h : μ {u | u ∈ F ∧ (x u : ℂ) ∈ ({z} : Set ℂ)} = 0 by rw [h,mul_zero]
    by_cases hz : loc z ∈ F
    · refine measure_mono_null (t := {loc z}) ?_ (atom _ hz)
      rintro u ⟨hu,h⟩
      exact (inv u hu).symm.trans (congrArg loc (mem_singleton_iff.mp h))
    · have empty : {u | u ∈ F ∧ (x u : ℂ) ∈ ({z} : Set ℂ)} = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro u ⟨hu,h⟩
        exact hz (by rw [← mem_singleton_iff.mp h,inv _ hu]; exact hu)
      rw [empty,measure_empty]
  · intro u hu
    simpa using bound u hu
  · intro u hu
    rw [inv _ hu]
    exact ⟨hu,rfl⟩
  · intro A
    rw [eq,ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr pos)]

end Matheron.Contact
