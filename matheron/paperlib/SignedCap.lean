import PhysicalCut

/-! The two ends use the same change of variables, with a signed scale.
The image of volume carries the reciprocal of the squared scale. -/
open Set MeasureTheory Filter Matheron.Contact.Oscillation
open scoped ENNReal ComplexConjugate
noncomputable section
namespace Matheron.Contact.Tangential
local notation "Y" => EuclideanSpace ℝ (Fin 4)

def foldCap (pack : ℝ × Y → Five) (H b t : ℝ) (p : Base × Y) : Chart :=
  (H + b*(p.1.2-t*p.1.1),pack (b*p.1.1,p.2))

variable {pack : ℝ × Y → Five} {b : ℝ}

theorem foldCap_preserving (hp : MeasurePreserving pack) (H t : ℝ) (hb : b ≠ 0) :
    MeasurePreserving (foldCap pack H b t) volume
      (ENNReal.ofReal ((b^2)⁻¹) • (volume : Measure Chart)) := by
  have sh : MeasurePreserving (fun z : Base => (z.1,z.2 - t*z.1)) := by
    exact MeasurePreserving.skew_product (g := fun u r : ℝ => r-t*u)
      (MeasurePreserving.id (volume : Measure ℝ))
      (show Measurable (fun z : Base => z.2 - t*z.1) by fun_prop)
      (Eventually.of_forall fun u => (measurePreserving_sub_right volume (t*u)).map_eq)
  have rot : MeasurePreserving (fun z : Base => (z.2 - t*z.1,z.1)) :=
    Measure.measurePreserving_swap.comp sh
  let c := ENNReal.ofReal ((b^2)⁻¹)
  have sc : MeasurePreserving (fun z : Base => b • z) volume (c • volume) := by
    refine ⟨measurable_const_smul b,?_⟩
    have dim : Module.finrank ℝ Base = 2 := by simp [Base,Module.finrank_prod]
    rw [Measure.map_addHaar_smul volume hb,dim,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg b))]
  have q := (sc.comp rot).prod (MeasurePreserving.id (volume : Measure Y))
  rw [Measure.prod_smul_left] at q
  let T (p : Base × Y) : Chart := (H+p.1.1,pack (p.1.2,p.2))
  have m : MeasurePreserving T :=
    ((measurePreserving_add_left (volume : Measure ℝ) H).prod hp).comp
      (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure Y))
  have m' : MeasurePreserving T (c • volume) (c • volume) :=
    ⟨m.measurable,by rw [Measure.map_smul,m.map_eq]; exact m.measurable.aemeasurable⟩
  exact m'.comp q

namespace SlabChart

def traceWeight (A : SlabChart) (pack : ℝ × Y → Five) (H b t : ℝ) : Density :=
  fun z => ∫ y : Y, A.body.indicator (fun x => Complex.exp (A.exponent x))
    (foldCap pack H b t (z,y))

def Fits (A : SlabChart) (pack : ℝ × Y → Five) (H b t r M : ℝ) : Prop :=
  ∀ z ∈ gate t r, ∀ y, foldCap pack H b t (z,y) ∈ A.body → z ∈ box M

variable {A : SlabChart} {H t r M : ℝ}

private theorem wave_factor (A : SlabChart) (pack : ℝ × Y → Five) (H b t : ℝ)
    (z : Base) (y : Y) :
    (↑(b^2) : ℂ) * A.integrand (foldCap pack H b t (z,y)) =
      E H * (wave b t z * Complex.exp (A.exponent (foldCap pack H b t (z,y)))) := by
  have phase : E (foldCap pack H b t (z,y)).1 =
      E H * Complex.exp (↑(b*(t*z.1-z.2)) * Complex.I) := by
    simp only [foldCap,E,← Complex.exp_add,← add_mul,← Complex.ofReal_add]
    congr 3
    ring
  rw [integrand,phase,complexWeight,wave,Complex.ofReal_pow]
  ring

/-- Fubini with the actual exponential weight on each four-dimensional section. -/
theorem signed_cap (hc : IsCompact A.body) (hp : MeasurePreserving pack)
    (hb : b ≠ 0) (fit : A.Fits pack H b t r M) :
    (∫ x in A.body ∩ {x | (x.1-H)/b ≤ r}, A.integrand x) =
      E H * sample (A.traceWeight pack H b t) b t r M := by
  let U := A.body ∩ {x | (x.1-H)/b ≤ r}
  let f := U.indicator A.integrand
  have m : MeasurableSet U := hc.measurableSet.inter
    (measurableSet_le ((measurable_fst.sub measurable_const).div_const _) measurable_const)
  have int : Integrable f :=
    ((A.continuous_integrand.continuousOn.integrableOn_compact hc).mono_set
      inter_subset_left).integrable_indicator m
  have pres := foldCap_preserving hp H t hb
  have fi := pres.integrable_comp_of_integrable (int.smul_measure ENNReal.ofReal_ne_top)
  change Integrable (fun p : Base × Y => f (foldCap pack H b t p)) volume at fi
  have e := integral_map_of_stronglyMeasurable (μ := volume) pres.measurable
    (A.continuous_integrand.stronglyMeasurable.indicator m)
  rw [pres.map_eq,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg b)),
    Complex.real_smul,Complex.ofReal_inv] at e
  have tr : (∫ x in U, A.integrand x) =
      ((b^2 : ℝ) : ℂ) * ∫ p : Base × Y, f (foldCap pack H b t p) := by
    rw [← integral_indicator m,← e,mul_inv_cancel_left₀ (by exact_mod_cast pow_ne_zero 2 hb :
      ((b^2 : ℝ) : ℂ) ≠ 0)]
  rw [tr,Measure.volume_eq_prod (α := Base) (β := Y),integral_prod _ fi,
    sample,← integral_indicator ((compact_box M).measurableSet.inter (measurable_gate t r)),
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have cond (y : Y) : foldCap pack H b t (z,y) ∈ U ↔
      foldCap pack H b t (z,y) ∈ A.body ∧ z ∈ gate t r := by
    simp only [U,mem_inter_iff,mem_ofPred_eq,foldCap,gate,add_sub_cancel_left,
      mul_div_cancel_left₀ _ hb,sub_le_iff_le_add]
  by_cases inside : z ∈ box M ∩ gate t r
  · rw [indicator_of_mem inside,traceWeight,← integral_const_mul,← integral_const_mul,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hz : foldCap pack H b t (z,y) ∈ A.body
    · rw [show f = U.indicator A.integrand from rfl,indicator_of_mem ((cond y).mpr ⟨hz,inside.2⟩),
        indicator_of_mem hz,wave_factor]
    simp [f,indicator_of_notMem hz,indicator_of_notMem
      (show foldCap pack H b t (z,y) ∉ U from fun h => hz ((cond y).mp h).1)]
  have out (y : Y) : foldCap pack H b t (z,y) ∉ U := by
    rw [cond]
    exact fun h => inside ⟨fit z h.2 y h.1,h.2⟩
  simp [f,indicator_of_notMem inside,indicator_of_notMem (out _)]

end SlabChart
end Matheron.Contact.Tangential
