import FibreEntire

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

/-- The two sums agree in the product of their entire transforms. -/
def Match (A : Set (X × ℝ)) (B : Set (Y × ℝ)) :=
  ∀ (f : X →L[ℝ] ℂ) (g : Y →L[ℝ] ℂ) (t : ℂ),
    spectrum (fuse A B) (f.coprod g) t = spectrum (fuse A (-B)) (f.coprod g) t

private theorem scale (ha : IsCompact A) (va : Convex ℝ A)
    (hb : IsCompact B) (vb : Convex ℝ B)
    (f : X →L[ℝ] ℂ) (g : Y →L[ℝ] ℂ) (t : ℂ) :
    (Complex.exp t - Complex.exp (-t))^2 * spectrum (fuse A B) (f.coprod g) t =
      t^2 * ((Z (grow A) f t * Z B g t + Z A f t * Z (grow B) g t -
        (Complex.exp t + Complex.exp (-t)) * Z A f t * Z B g t) *
        (Z (grow A) (-f) (-t) * Z B (-g) (-t) + Z A (-f) (-t) * Z (grow B) (-g) (-t) -
        (Complex.exp t + Complex.exp (-t)) * Z A (-f) (-t) * Z B (-g) (-t))) := by
  have neg : -(f.coprod g) = (-f).coprod (-g) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [neg_apply,ContinuousLinearMap.coprod_apply,neg_add]
  have h := transform_fuse ha va hb vb (-f) (-g) (-t)
  rw [neg_neg,← neg_sub,neg_mul,neg_mul,neg_inj,add_comm (Complex.exp (-t))] at h
  rw [spectrum,neg,sq,sq,mul_mul_mul_comm,mul_mul_mul_comm t t,
    transform_fuse ha va hb vb f g t,h, mul_assoc (Complex.exp t + _) (Z A f t),
    mul_assoc (Complex.exp t + _) (Z A (-f) (-t))]

/-- Difference of spectra factors into one determinant for each body.
No division by the extrusion factor, which can vanish, is needed. -/
theorem difference (ha : IsCompact A) (va : Convex ℝ A)
    (hb : IsCompact B) (vb : Convex ℝ B)
    (f : X →L[ℝ] ℂ) (g : Y →L[ℝ] ℂ) (t : ℂ) :
    (Complex.exp t - Complex.exp (-t))^2 * (spectrum (fuse A B) (f.coprod g) t -
        spectrum (fuse A (-B)) (f.coprod g) t) = t^2 * (-det A f t * det B g t) := by
  rw [mul_sub,scale ha va hb vb,scale ha va hb.neg vb.neg,← mul_sub,grow_neg,
    reflected hb g t,reflected hb (-g) (-t),reflected (grow_compact hb) g t,
    reflected (grow_compact hb) (-g) (-t),neg_neg,neg_neg]
  exact congrArg (t^2 * ·) (defect _ _ _ _ _ _ _ _ _)

end Matheron.Fibre
