import VerticalSlices
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.Prod

open Set Metric MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre

private theorem integrated {X Y : Type} [MeasureSpace X] [MeasureSpace Y]
    [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)]
    {f r : X → ℂ} {g s : Y → ℂ} (hf : Integrable f) (hr : Integrable r)
    (hg : Integrable g) (hs : Integrable s) {c t d : ℂ} {w : X × Y → ℂ}
    (h : ∀ p : X × Y, d * w p = t * (r p.1*g p.2 + f p.1*s p.2 - c * (f p.1*g p.2))) :
    d * (∫ p, w p) = t * ((∫ x, r x)*(∫ y, g y) + (∫ x, f x)*(∫ y, s y) -
      c*((∫ x, f x)*(∫ y, g y))) := by
  rw [Measure.volume_eq_prod,← integral_const_mul]
  simp_rw [h]
  rw [integral_const_mul]
  have i := hr.mul_prod hg
  have j := hf.mul_prod hs
  have k := hf.mul_prod hg
  rw [integral_sub (show Integrable (fun p : X × Y => r p.1*g p.2 + f p.1*s p.2)
    (volume.prod volume) from i.add j) (k.const_mul c),integral_add i j,integral_const_mul,
    integral_prod_mul,integral_prod_mul,integral_prod_mul]

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set (X × ℝ)} {B : Set (Y × ℝ)}

def weight (A : Set (X × ℝ)) (f : X →L[ℝ] ℂ) (t : ℂ) (x : X) :=
  Complex.exp (f x) * moment t (slice A x)

private theorem weighted {u v w a b r s c t d : ℂ}
    (h : d*w = t * (r*b+a*s-c*a*b)) :
    d * (u*v*w) = t * (u*r*(v*b) + u*a*(v*s) - c*(u*a*(v*b))) := by
  linear_combination u*v*h

private theorem combine (ha : IsCompact A) (va : Convex ℝ A)
    (hb : IsCompact B) (vb : Convex ℝ B)
    (f : X →L[ℝ] ℂ) (g : Y →L[ℝ] ℂ) (t : ℂ) (p : X × Y) :
    (Complex.exp t - Complex.exp (-t)) * weight (fuse A B) (f.coprod g) t p =
      t * (weight (grow A) f t p.1 * weight B g t p.2 +
           weight A f t p.1 * weight (grow B) g t p.2 -
        (Complex.exp t + Complex.exp (-t)) * (weight A f t p.1 * weight B g t p.2)) := by
  simp only [weight,ContinuousLinearMap.coprod_apply,Complex.exp_add]
  exact weighted (extrusion (slice_compact ha p.1) (slice_convex va p.1)
    (slice_compact hb p.2) (slice_convex vb p.2) t)

variable [MeasureSpace X] [MeasureSpace Y]
    [BorelSpace X] [BorelSpace Y] [SecondCountableTopology Y]
    [IsFiniteMeasureOnCompacts (volume : Measure X)] [IsFiniteMeasureOnCompacts (volume : Measure Y)]
    [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)]

/-- Fourier–Laplace transform in product coordinates. -/
def Z (A : Set (X × ℝ)) (f : X →L[ℝ] ℂ) (t : ℂ) :=
  ∫ p in A, Complex.exp (f p.1 + t*p.2)

theorem separate (ha : IsCompact A) (f : X →L[ℝ] ℂ) (t : ℂ) :
    Integrable (weight A f t) ∧ Z A f t = ∫ x, weight A f t x := by
  let F (p : X × ℝ) := Complex.exp (f p.1 + t*p.2)
  have int : Integrable (A.indicator F) ((volume : Measure X).prod volume) :=
    (integrable_indicator_iff ha.measurableSet).mpr
      ((show Continuous F by unfold F; fun_prop).continuousOn.integrableOn_compact ha)
  have e : weight A f t = fun x => ∫ z : ℝ, A.indicator F (x,z) := by
    funext x
    rw [weight,moment,← integral_indicator (slice_compact ha x).measurableSet,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : (x,z) ∈ A <;> simp [slice,h,F,Complex.exp_add]
  rw [e]
  refine ⟨int.integral_prod_left,?_⟩
  rw [Z,Measure.volume_eq_prod,← integral_indicator ha.measurableSet]
  exact integral_prod _ int

/-- Fubini with a common vertical direction. Integrating over the extrusion
removes any need to choose measurable endpoint functions. -/
theorem transform_fuse (ha : IsCompact A) (va : Convex ℝ A)
    (hb : IsCompact B) (vb : Convex ℝ B)
    (f : X →L[ℝ] ℂ) (g : Y →L[ℝ] ℂ) (t : ℂ) :
    (Complex.exp t - Complex.exp (-t)) * Z (fuse A B) (f.coprod g) t =
      t * (Z (grow A) f t * Z B g t + Z A f t * Z (grow B) g t -
        (Complex.exp t + Complex.exp (-t)) * (Z A f t * Z B g t)) := by
  obtain ⟨ia,za⟩ := separate ha f t
  obtain ⟨ib,zb⟩ := separate hb g t
  obtain ⟨ic,zc⟩ := separate (grow_compact ha) f t
  obtain ⟨id,zd⟩ := separate (grow_compact hb) g t
  rw [(separate (X := X × Y) (A := fuse A B) (fuse_compact ha hb) (f.coprod g) t).2,
    za,zb,zc,zd]
  exact integrated ia ic ib id (combine ha va hb vb f g t)

end Matheron.Fibre
