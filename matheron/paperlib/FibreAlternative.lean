import FibreDefect

open Set MeasureTheory Filter
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre

variable {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasureSpace Y] [BorelSpace Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [(volume : Measure X).IsAddHaarMeasure] [(volume : Measure Y).IsAddHaarMeasure]
    {A : Set (X × ℝ)} {B : Set (Y × ℝ)}

/-- One determinant vanishes identically, with the same choice at every
horizontal and vertical frequency. -/
theorem alternative (ha : IsCompact A) (va : Convex ℝ A)
    (hb : IsCompact B) (vb : Convex ℝ B) (h : Match A B) :
    (∀ f t, det A f t = 0) ∨ ∀ g t, det B g t = 0 := by
  by_cases a : ∀ f t, det A f t = 0
  · exact Or.inl a
  push Not at a
  obtain ⟨f,t,ht⟩ := a
  refine Or.inr fun g u => ?_
  have van : (fun z => -det A f z * det B g z) =ᶠ[𝓝 (1:ℂ)] fun _ => 0 := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℂ) ≠ 0)] with z hz
    have e := difference ha va hb vb f g z
    rw [h,sub_self,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero 2 hz)
  have both := ((entire_det ha f).neg.mul (entire_det hb g)).eq_of_eventuallyEq
    analyticOnNhd_const van
  have b : det B g =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [((entire_det ha f) t trivial).continuousAt.eventually_ne ht] with z hz
    exact (mul_eq_zero.mp (show -det A f z * det B g z = 0 from congrFun both z)).resolve_left
      (neg_ne_zero.mpr hz)
  exact congrFun ((entire_det hb g).eq_of_eventuallyEq analyticOnNhd_const b) u

private theorem scale_ne : Complex.exp 1 - Complex.exp (-1) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro e
  have h := congrArg (‖·‖) e
  simp only [Complex.norm_exp,Complex.neg_re,Complex.one_re,Real.exp_eq_exp] at h
  norm_num at h

theorem match_of_det (ha : IsCompact A) (va : Convex ℝ A)
    (hb : IsCompact B) (vb : Convex ℝ B) (h : ∀ f t, det A f t = 0) :
    Match A B := by
  intro f g t
  have loc : spectrum (fuse A B) (f.coprod g) =ᶠ[𝓝 (1:ℂ)]
      spectrum (fuse A (-B)) (f.coprod g) := by
    have cont : Continuous (fun z : ℂ => Complex.exp z - Complex.exp (-z)) := by fun_prop
    filter_upwards [cont.continuousAt.eventually_ne scale_ne] with z hz
    have e := difference ha va hb vb f g z
    rw [h,neg_zero,zero_mul,mul_zero] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 hz))
  have a := entire_spectrum (X := X × Y) (A := fuse A B) (fuse_compact ha hb) (f.coprod g)
  have b := entire_spectrum (X := X × Y) (A := fuse A (-B)) (fuse_compact ha hb.neg) (f.coprod g)
  exact congrFun (a.eq_of_eventuallyEq b loc) t

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasureSpace U]
    [BorelSpace U] [FiniteDimensional ℝ U] [(volume : Measure U).IsAddHaarMeasure]

/-- Every compact convex test body works on one fixed side of the pair. -/
theorem replacement (ha : IsCompact A) (va : Convex ℝ A)
    (hb : IsCompact B) (vb : Convex ℝ B) (h : Match A B) :
    (∀ T : Set (U × ℝ), IsCompact T → Convex ℝ T → Match A T) ∨
     ∀ T : Set (U × ℝ), IsCompact T → Convex ℝ T → Match B T := by
  rcases alternative ha va hb vb h with a|b
  · exact Or.inl fun _ c v => match_of_det ha va c v a
  · exact Or.inr fun _ c v => match_of_det hb vb c v b

end Matheron.Fibre
