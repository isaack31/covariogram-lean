import SquareProfile
import SquareModes

open Set MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes
abbrev Chart := (Base × Base) × Base

private theorem integrated {μ ν : Measure Base} [SFinite μ] [SFinite ν]
    {a b c d e f : Base → ℂ}
    (i : Integrable a μ) (j : Integrable b μ) (k : Integrable c μ)
    (l : Integrable d ν) (m : Integrable e ν) (n : Integrable f ν)
    (s t u : ℂ) :
    (∫ p : Base × Base, a p.1 * (s * d p.2) + b p.1 * (t * e p.2) +
      c p.1 * (u * f p.2) ∂μ.prod ν) =
    (∫ x, a x ∂μ) * (s * ∫ y, d y ∂ν) + (∫ x, b x ∂μ) * (t * ∫ y, e y ∂ν) +
      (∫ x, c x ∂μ) * (u * ∫ y, f y ∂ν) := by
  have x := i.mul_prod (l.const_mul s)
  have y := j.mul_prod (m.const_mul t)
  have z := k.mul_prod (n.const_mul u)
  have xy : Integrable (fun p : Base × Base => a p.1 * (s * d p.2) +
      b p.1 * (t * e p.2)) (μ.prod ν) := x.add y
  rw [integral_add xy z,integral_add x y,
    integral_prod_mul a (fun x => s*d x),integral_prod_mul b (fun x => t*e x),
    integral_prod_mul c (fun x => u*f x),integral_const_mul,integral_const_mul,integral_const_mul]

theorem tensor {D E : Set Base} (k : IsCompact D) (l : IsCompact E)
    {u v : Base → Triple} (i : SummableOn D u) (j : SummableOn E v)
    (a : Triple) (f g : Test) :
    (∫ x in D ×ˢ E, Complex.exp (f x.1) * Complex.exp (g x.2) *
      pair (u x.1) (scale a (v x.2))) = pair (column D u f) (scale a (column E v g)) := by
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  simp only [pair,column,horizontal,scale]
  rw [← integrated (tilted_integrable k i.1 f) (tilted_integrable k i.2.1 f)
    (tilted_integrable k i.2.2 f) (tilted_integrable l j.1 g) (tilted_integrable l j.2.1 g)
    (tilted_integrable l j.2.2 g)]
  apply integral_congr_ae
  filter_upwards with p
  ring

def fibre (K : Set Chart) (p : Base × Base) : Set Base := {w | (p,w) ∈ K}

/-- Fubini in the last two coordinates. -/
theorem separate_plane {K : Set Chart} (k : IsCompact K) (f g : Test) (t : ℂ) :
    laplace K (diagonal f g t) = ∫ p : Base × Base,
      Complex.exp (f p.1) * Complex.exp (g p.2) * Square.diag (fibre K p) t := by
  let F (x : Chart) := Complex.exp (diagonal f g t x)
  have int : Integrable (K.indicator F) ((volume : Measure (Base × Base)).prod volume) :=
    (integrable_indicator_iff k.measurableSet).mpr
      ((show Continuous F from (diagonal f g t).continuous.cexp).continuousOn.integrableOn_compact k)
  rw [laplace,Measure.volume_eq_prod,← integral_indicator k.measurableSet,integral_prod _ int]
  apply integral_congr_ae
  filter_upwards with p
  have m : MeasurableSet (fibre K p) :=
    k.isClosed.measurableSet.preimage (measurable_const.prodMk measurable_id)
  rw [Square.diag,Z,← integral_indicator m,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : (p,w) ∈ K <;>
    simp [F,hw,fibre,diagonal,Complex.exp_add,mul_assoc]

end Matheron.Fibre.Modes
