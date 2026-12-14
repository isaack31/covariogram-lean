import LensRadial
import LensReal

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D S : Set Base} {r : Base → ℝ}

private theorem flip_integral (k : IsCompact D) {s : Base}
    (sym : ∀ x, x ∈ D ↔ s-x ∈ D) (u : Base → ℂ) (f : Test) :
    horizontal D (fun x => u (s-x)) f = Complex.exp (f s) * horizontal D u (-f) := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  unfold horizontal
  rw [← integral_indicator k.measurableSet,← integral_sub_left_eq_self _ volume s,
    ← integral_indicator k.measurableSet,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ D
  · rw [indicator_of_mem ((sym x).mp hx),indicator_of_mem hx]
    simp [sub_eq_add_neg,Complex.exp_add,mul_assoc]
  · rw [indicator_of_notMem (mt (sym x).mpr hx),indicator_of_notMem hx,mul_zero]

/-- Reflection of the base forces reflection of the profile. Analytic
continuation avoids division at complex zeros of the unweighted transform. -/
theorem MomentEven.reflect (h : MomentEven D r 1) (k : IsCompact D) (b : Convex ℝ D)
    (full : (interior D).Nonempty) (c : ContinuousOn r D) {o : Base}
    (sym : ∀ x, x ∈ D ↔ o+o-x ∈ D) : CommonCentre D r o := by
  let g (x : Base) := (r x : ℂ)
  let s := o+o
  let u (x : Base) := g (s-x)
  let V := horizontal D (fun _ => 1)
  have a : ContinuousOn (fun x => r (s-x)) D :=
    c.comp (continuous_const.sub continuous_id).continuousOn (fun x hx => (sym x).mp hx)
  have j : ContinuousOn g D := by unfold g;fun_prop
  have t : ContinuousOn u D := j.comp (continuous_const.sub continuous_id).continuousOn
    (fun x hx => (sym x).mp hx)
  have tv : AnalyticOnNhd ℂ V univ :=
    entire_horizontal k (integrableOn_const k.measure_lt_top.ne)
  have nz : V 0 ≠ 0 := by
    have d := (weight_pos k full 0).ne'
    simpa [V,horizontal,← integral_complex_ofReal,Complex.ofReal_exp] using
      (Complex.ofReal_ne_zero.mpr d)
  have ev : horizontal D u =ᶠ[𝓝 (0 : Test)] horizontal D g := by
    have ct : ContinuousAt (fun f => V (-f)) (0 : Test) :=
      (tv _ (mem_univ _)).continuousAt.comp continuous_neg.continuousAt
    filter_upwards [ct.eventually_ne (show V (-0) ≠ 0 by rwa [neg_zero])] with f hf
    apply mul_right_cancel₀ hf
    have id : horizontal D g f * V (-f) = horizontal D g (-f) * V f := by
      simpa only [pow_one] using h f
    have i : V f = Complex.exp (f s) * V (-f) := flip_integral k sym (fun _ => 1) f
    have m : horizontal D u f = Complex.exp (f s) * horizontal D g (-f) := flip_integral k sym g f
    rw [m,id,i]
    ring
  have iu : IntegrableOn u D := t.integrableOn_compact k
  have ig : IntegrableOn g D := j.integrableOn_compact k
  have same := (entire_horizontal k iu).eqOn_of_preconnected_of_eventuallyEq
    (entire_horizontal k ig) isPreconnected_univ (mem_univ _) ev
  have z (f : Test) : horizontal D (fun x => u x - g x) f = 0 := by
    unfold horizontal
    simp_rw [mul_sub]
    rw [integral_sub (tilted_integrable k iu f) (tilted_integrable k ig f),sub_eq_zero]
    exact same (mem_univ f)
  refine ⟨sym,fun x hx => extend_eq b full a c ?_ hx⟩
  intro x hx
  have e := density_zero k (g := fun y => u y - g y) (iu.sub ig) z hx
    ((t.sub j).continuousAt (mem_interior_iff_mem_nhds.mp hx))
  exact Complex.ofReal_injective (sub_eq_zero.mp e)

/-- Planar rigidity for continuous profiles whose individual level
sets lie on concentric homothetic ellipses, using only the first real ratio. -/
theorem FirstRatio.spherical {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : FirstRatio D r) (k : IsCompact D) (b : Convex ℝ D) (full : (interior D).Nonempty)
    (c : ContinuousOn r D) (e : Base ≃L[ℝ] E) (o : Base) (l : SphericalLevels D r e o) :
    CommonCentre D r o := by
  have m := momentEven_of_ratio (j := 1) h k full c
  exact m.reflect k b full c (m.radial_base k b full c e o l)

end Matheron.Fibre.Modes.Horizontal
