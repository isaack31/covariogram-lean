import HorizontalReduction

open Set Module MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

open Filter Metric
variable {D : Set Base} {r : Base → ℝ}

def tilt (D : Set Base) (u : Base → ℝ) (l : Base →L[ℝ] ℝ) (t : ℝ) :=
  ∫ x in D, Real.exp (t*l x) * u x

private theorem cast_tilt (D : Set Base) (u : Base → ℝ) (l : Base →L[ℝ] ℝ) (t : ℝ) :
    (tilt D u l t : ℂ) =
      horizontal D (fun x => (u x : ℂ)) (Complex.ofRealCLM.comp (t • l)) := by
  simp [tilt,horizontal,← integral_complex_ofReal,Complex.ofReal_exp]

theorem TwoEven.real (h : TwoEven D r) (j : ℕ) (hj : j ∈ ({1,2} : Set ℕ))
    (l : Base →L[ℝ] ℝ) (t : ℝ) :
    tilt D (fun x => r x ^ j) l t * tilt D (fun _ => 1) (-l) t =
    tilt D (fun x => r x ^ j) (-l) t * tilt D (fun _ => 1) l t := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,cast_tilt,Complex.ofReal_pow,Complex.ofReal_one,smul_neg,
    ContinuousLinearMap.comp_neg]
  exact h _ j hj

private theorem tilt_deriv (k : IsCompact D) (c : ContinuousOn r D) (l : Base →L[ℝ] ℝ) :
    HasDerivAt (tilt D r l) (∫ x in D, l x * r x) 0 := by
  let F (t : ℝ) (x : Base) := Real.exp (t*l x)*r x
  let G (t : ℝ) (x : Base) := Real.exp (t*l x)*l x*r x
  have cf (t) : IntegrableOn (F t) D := (show ContinuousOn (F t) D by
    unfold F;fun_prop).integrableOn_compact k
  have cg : IntegrableOn (G 0) D := (show ContinuousOn (G 0) D by
    unfold G;fun_prop).integrableOn_compact k
  have core : Continuous (fun z : ℝ × Base => Real.exp (z.1*l z.2)*l z.2) := by fun_prop
  have cr : ContinuousOn (fun z : ℝ × Base => r z.2) (closedBall (0:ℝ) 1 ×ˢ D) :=
    c.comp continuous_snd.continuousOn (fun _ hx => hx.2)
  obtain ⟨R,b⟩ := ((isCompact_closedBall (0:ℝ) 1).prod k).exists_bound_of_continuousOn
    (core.continuousOn.mul cr)
  have bd : ∀ᵐ x ∂(volume.restrict D), ∀ t ∈ closedBall (0:ℝ) 1, ‖G t x‖ ≤ R := by
    filter_upwards [ae_restrict_mem k.measurableSet] with x hx t ht
    exact b (t,x) ⟨ht,hx⟩
  have diff (x) (t : ℝ) : HasDerivAt (fun w => F w x) (G t x) t := by
    simpa only [one_mul] using! (((hasDerivAt_id' t).mul_const (l x)).exp.mul_const (r x))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (closedBall_mem_nhds 0 zero_lt_one) (Eventually.of_forall fun t => (cf t).aestronglyMeasurable)
    (cf 0) cg.aestronglyMeasurable bd (integrableOn_const k.measure_lt_top.ne)
    (Eventually.of_forall fun x t _ => diff x t)).2
  simpa only [G,zero_mul,Real.exp_zero,one_mul] using! h

/-- Differentiate the two cross-multiplied identities. No division by a
weighted mass is needed, even for a scale vanishing on the boundary. -/
theorem TwoEven.barycentres (h : TwoEven D r) (k : IsCompact D) (c : ContinuousOn r D)
    (j : ℕ) (hj : j ∈ ({1,2} : Set ℕ)) (l : Base →L[ℝ] ℝ) :
    (∫ x in D, l x * r x ^ j) * volume.real D =
      (∫ x in D, r x ^ j) * ∫ x in D, l x := by
  have u := tilt_deriv k (c.pow j)
  have w := tilt_deriv k (r := fun _ => 1) continuousOn_const
  have e := ((u l).fun_mul (w (-l))).unique (((u (-l)).fun_mul (w l)).congr_of_eventuallyEq
    (Eventually.of_forall (h.real j hj l)))
  simp [tilt,integral_neg] at e
  linarith

end Matheron.Fibre.Modes.Horizontal
