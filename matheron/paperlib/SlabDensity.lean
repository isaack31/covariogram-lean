import RemoveDamping
import LaplaceConvergence

/-! A physical slab is a Laplace integral of weighted sections.
The oscillating factor i already belongs to the section density. -/
open Set MeasureTheory Filter Matheron.Contact.Oscillation
open scoped Topology
noncomputable section
namespace Matheron.Contact.Tangential.SlabChart

def weighted (A : SlabChart) (x : ℝ) :=
  ∫ y in section5 A.body x, complexWeight A.exponent (x,y)

variable {A : SlabChart}

theorem measurable_weighted (k : IsCompact A.body) : Measurable A.weighted := by
  let G := A.body.indicator (complexWeight A.exponent)
  have cg : Continuous (complexWeight A.exponent) := by unfold complexWeight; fun_prop
  have mg : Measurable G := cg.measurable.indicator k.measurableSet
  have eq : A.weighted = fun x => ∫ y : Five, G (x,y) := by
    funext x
    rw [weighted,← integral_indicator (compact_section5 k x).measurableSet]
    rfl
  rw [eq]
  exact mg.stronglyMeasurable.integral_prod_right'.measurable

private theorem factor (A : SlabChart) (a : ℝ) (z : Chart) :
    (A.attenuate a).integrand z =
      complexWeight A.exponent z * decay ((a:ℂ)+Complex.I) z.1 := by
  rw [integrand,weight_at,decay,E,damp,Complex.ofReal_exp,Complex.ofReal_neg,
    Complex.ofReal_neg,Complex.ofReal_mul]
  rw [← mul_assoc,← Complex.exp_add,mul_comm (complexWeight _ _)]
  congr 2
  ring

theorem total_laplace (k : IsCompact A.body) (side : ∀ z ∈ A.body, 0 ≤ z.1) (a : ℝ) :
    (A.attenuate a).total =
      ∫ x in Ioi (0:ℝ), A.weighted x * decay ((a:ℂ)+Complex.I) x := by
  have i : Integrable (A.body.indicator (A.attenuate a).integrand)
      ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff k.measurableSet).mpr
      ((A.attenuate a).continuous_integrand.continuousOn.integrableOn_compact k)
  have zero : ∀ x ∉ Ici (0:ℝ), A.weighted x * decay ((a:ℂ)+Complex.I) x = 0 := by
    intro x hx
    have e : section5 A.body x = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y hy => hx (side (x,y) hy)
    simp [weighted,e]
  change (∫ z in A.body, (A.attenuate a).integrand z) = _
  rw [Measure.volume_eq_prod,← integral_indicator k.measurableSet,integral_prod _ i,
    ← integral_Ici_eq_integral_Ioi,setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  apply integral_congr_ae
  filter_upwards with x
  rw [weighted,← integral_mul_const,← integral_indicator (compact_section5 k x).measurableSet]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : (x,y) ∈ A.body
  · rw [indicator_of_mem h,indicator_of_mem (show y ∈ section5 A.body x from h),factor]
  rw [indicator_of_notMem h,indicator_of_notMem (show y ∉ section5 A.body x from h)]

theorem scaled_laplace (k : IsCompact A.body) (side : ∀ z ∈ A.body, 0 ≤ z.1)
    {b : ℝ} (pb : 0 < b) (a ρ : ℝ) :
    (A.attenuate (a+b⁻¹*ρ)).total = (b:ℂ) *
      ∫ u in Ioi (0:ℝ), A.weighted (b*u) * decay ((b:ℂ)*(a+Complex.I)+ρ) u := by
  let f (x : ℝ) := A.weighted x * decay ((↑(a+b⁻¹*ρ):ℂ)+Complex.I) x
  have eq (u : ℝ) : f (b*u) = A.weighted (b*u) * decay ((b:ℂ)*(a+Complex.I)+ρ) u := by
    unfold f decay
    push_cast
    congr 2
    have ne := Complex.ofReal_ne_zero.mpr pb.ne'
    field_simp
    ring
  have e := integral_comp_mul_left_Ioi' f 0 pb
  rw [mul_zero] at e
  rw [total_laplace k side]
  change (∫ x in Ioi (0:ℝ), f x) = _
  rw [← e,Complex.real_smul]
  simp_rw [eq]

end Matheron.Contact.Tangential.SlabChart
