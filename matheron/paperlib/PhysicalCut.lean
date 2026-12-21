import TangentRows

/-! Exact decomposition in one tilted chart. The two closed ends may both
be used, since the joining hyperplane is null for six-dimensional volume. -/
open Set MeasureTheory Filter Matheron.Contact.Oscillation
open scoped ENNReal NNReal
noncomputable section
namespace Matheron.Contact.Tangential
namespace SlabChart

def integrand (A : SlabChart) (z : Chart) := E z.1 * complexWeight A.exponent z

def total (A : SlabChart) := ∫ z in A.body, A.integrand z

theorem continuous_integrand (A : SlabChart) : Continuous A.integrand := by
  unfold integrand E complexWeight
  fun_prop

variable {A : SlabChart} {W R : ℝ}

/-- The closed endpoints overlap the middle only on a null set. -/
theorem cut (hc : IsCompact A.body) (wide : 2*R ≤ W) :
    A.total - ((∫ z in A.body ∩ {z | z.1 ≤ R}, A.integrand z) +
      ∫ z in A.body ∩ {z | W-R ≤ z.1}, A.integrand z) =
    block A.body (complexWeight A.exponent) R (W-R) := by
  have int := A.continuous_integrand.continuousOn.integrableOn_compact
    (μ := volume) hc
  have seam : ∀ᵐ z : Chart, z.1 ≠ W-R :=
    Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x : ℝ, x ≠ W-R by
      simp [ae_iff])
  have split := setIntegral_union (f := A.integrand)
    (show Disjoint (A.body ∩ {z | z.1 ≤ W-R}) (A.body ∩ {z | W-R < z.1}) from
      disjoint_left.2 fun z h h' => (show z.1 ≤ W-R from h.2).not_gt h'.2)
    (hc.measurableSet.inter (measurable_fst measurableSet_Ioi))
    (int.mono_set inter_subset_left) (int.mono_set inter_subset_left)
  rw [show A.body ∩ {z | z.1 ≤ W-R} ∪ A.body ∩ {z | W-R < z.1} = A.body by
    ext z
    simp only [mem_union,mem_inter_iff,mem_ofPred_eq,← and_or_left]
    simp [le_or_gt z.1 (W-R)]] at split
  have bot : A.body ∩ {z | W-R ≤ z.1} =ᵐ[volume] A.body ∩ {z | W-R < z.1} := by
    filter_upwards [seam] with z hz
    simp only [mem_inter_iff,mem_ofPred_eq]
    exact and_congr_right fun _ => ⟨fun h => h.lt_of_ne (Ne.symm hz),le_of_lt⟩
  have cover : A.body ∩ {z | z.1 ≤ R} ∪ slab A.body R (W-R) = A.body ∩ {z | z.1 ≤ W-R} := by
    ext z
    simp only [slab,mem_union,mem_inter_iff,mem_preimage,mem_Ioc,mem_ofPred_eq,← and_or_left]
    exact and_congr_right fun _ => by constructor <;> intro h <;> rcases le_or_gt z.1 R with a | a <;> grind
  have parts := setIntegral_union (f := A.integrand)
    (show Disjoint (A.body ∩ {z | z.1 ≤ R}) (slab A.body R (W-R)) from
      disjoint_left.2 fun z h h' => (show z.1 ≤ R from h.2).not_gt (show R < z.1 from h'.2.1))
    (hc.measurableSet.inter (measurable_fst measurableSet_Ioc))
    (int.mono_set inter_subset_left) (int.mono_set inter_subset_left)
  rw [cover] at parts
  rw [total,split,parts,setIntegral_congr_set (f := A.integrand) bot]
  change _ = ∫ z in slab A.body R (W-R), A.integrand z
  abel

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K : Set X} {v : X →L[ℝ] ℂ} {o : X} {s : ℝ}

/-- The image, Jacobian and pointwise phase of the physical chart.
There is no transform identity in these data. -/
def Coordinates (A : SlabChart) (K : Set X) (v : X →L[ℝ] ℂ) (o : X) (s : ℝ) : Prop :=
  ∃ (e : X ≃ₜ Chart) (c : ℝ≥0), A.body = e '' K ∧
    Measure.map e volume = c • volume ∧ s * (c : ℝ) = 1 ∧
    ∀ x ∈ K, v (x-o) = ↑(-(e x).1) * Complex.I + A.exponent (e x)

theorem Coordinates.transform (h : A.Coordinates K v o s) (hc : IsCompact A.body) :
    Complex.I * s * Complex.exp (-v o) * exponentialTransform K v = A.total := by
  obtain ⟨e,c,im,vol,sc,phase⟩ := h
  have tr := setIntegral_map (μ := volume) (g := e) hc.measurableSet
    (f := A.integrand) A.continuous_integrand.aestronglyMeasurable e.continuous.measurable.aemeasurable
  rw [im,preimage_image_eq _ e.injective,vol,Measure.restrict_smul,
    integral_smul_nnreal_measure,NNReal.smul_def,Complex.real_smul,← im] at tr
  have one : (s : ℂ) * (c : ℂ) = 1 := by exact_mod_cast sc
  calc
    _ = (s : ℂ) * ∫ x in K, A.integrand (e x) := by
      rw [exponentialTransform,← integral_const_mul,← integral_const_mul]
      apply setIntegral_congr_fun (hc.isClosed.measurableSet.preimage e.continuous.measurable |>
        fun m => show MeasurableSet K by rwa [im,preimage_image_eq _ e.injective] at m)
      intro x hx
      have ph := phase x hx
      rw [map_sub] at ph
      simp only [integrand,complexWeight,E]
      rw [mul_assoc (Complex.I * _),← Complex.exp_add,add_comm (-v o),
        ← sub_eq_add_neg,ph,Complex.exp_add]
      ring
    _ = _ := by
      rw [← tr,← mul_assoc,one,one_mul]
      rfl

end SlabChart
end Matheron.Contact.Tangential
