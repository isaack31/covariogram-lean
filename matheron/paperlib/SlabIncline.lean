import SlabImage
import PhysicalBounds
import CanonicalFive

/- Two triangular changes of coordinates for a physical sweep. -/
open Set MeasureTheory Filter Matheron.Boundary
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

namespace Tangential

section
variable {P Q : Type} [NormedAddCommGroup P] [NormedAddCommGroup Q]
    [InnerProductSpace ℝ P] [InnerProductSpace ℝ Q]

def chartShear (f : P →L[ℝ] Q) : (P × Q) ≃L[ℝ] (P × Q) :=
  (ContinuousLinearEquiv.refl ℝ P).skewProd (ContinuousLinearEquiv.refl ℝ Q) f

theorem chartShear_apply (f : P →L[ℝ] Q) (z : P × Q) :
    chartShear f z = (z.1,z.2 + f z.1) := rfl

theorem chartShear_symm_apply (f : P →L[ℝ] Q) (z : P × Q) :
    (chartShear f).symm z = (z.1,z.2 - f z.1) := rfl

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q]
    [MeasurableSpace P] [BorelSpace P] [MeasurableSpace Q] [BorelSpace Q]

theorem chartShear_preserving (f : P →L[ℝ] Q) : MeasurePreserving (chartShear f) := by
  exact MeasurePreserving.skew_product (g := fun (x : P) (y : Q) => y + f x)
    (MeasurePreserving.id (volume : Measure P))
    (show Measurable (fun z : P × Q => z.2 + f z.1) from
      (continuous_snd.add (f.continuous.comp continuous_fst)).measurable)
    (Eventually.of_forall fun x => (measurePreserving_add_right volume (f x)).map_eq)

end

private def driftTerm (c : ℝ) : ℝ →L[ℝ] Five :=
  (c • ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))

/-- Take c = q*h/l when the first coordinate is depth divided by h. -/
def drift (c : ℝ) : Chart ≃L[ℝ] Chart := chartShear (driftTerm c)

theorem drift_apply (c : ℝ) (z : Chart) :
    drift c z = (z.1,z.2 + (c*z.1) • EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) := rfl

theorem drift_symm_apply (c : ℝ) (z : Chart) :
    (drift c).symm z = (z.1,z.2 - (c*z.1) • EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) := rfl

theorem drift_preserving (c : ℝ) : MeasurePreserving (drift c) :=
  chartShear_preserving (driftTerm c)

theorem drift_pack (c x u : ℝ) (w : Y) :
    drift c (x,packFive (u,w)) = (x,packFive (u+c*x,w)) := by
  rw [drift_apply]
  refine Prod.ext rfl ?_
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

private def inclineTerm (t : ℝ) : Five →L[ℝ] ℝ :=
  -(t • (EuclideanSpace.proj (0 : Fin 5) : Five →L[ℝ] ℝ))

/-- The first coordinate is now the phase height. -/
def incline (t : ℝ) : Chart ≃L[ℝ] Chart :=
  ((ContinuousLinearEquiv.prodComm ℝ ℝ Five).trans (chartShear (inclineTerm t))).trans
    (ContinuousLinearEquiv.prodComm ℝ Five ℝ)

theorem incline_apply (t : ℝ) (z : Chart) :
    incline t z = (z.1-t*z.2 0,z.2) := by
  change (z.1 + -(t*z.2 0),z.2) = _
  rw [sub_eq_add_neg]

theorem incline_symm_apply (t : ℝ) (z : Chart) :
    (incline t).symm z = (z.1+t*z.2 0,z.2) := by
  change (z.1 - -(t*z.2 0),z.2) = _
  rw [sub_neg_eq_add]

theorem incline_preserving (t : ℝ) : MeasurePreserving (incline t) := by
  have f : MeasurePreserving (Prod.swap : Chart → Five × ℝ) := Measure.measurePreserving_swap
  have g : MeasurePreserving (Prod.swap : Five × ℝ → Chart) := Measure.measurePreserving_swap
  exact g.comp ((chartShear_preserving (inclineTerm t)).comp f)

theorem incline_pack (t x u : ℝ) (w : Y) :
    incline t (x,packFive (u,w)) = (x-t*u,packFive (u,w)) := by
  rw [incline_apply,packFive_zero]

/-- An arbitrary volume preserving linear change leaves a scalar
Jacobian unchanged, including for a translated input chart. -/
theorem chart_map_trans {P : Type} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
    {g : P ≃ₜ Chart} {μ : Measure P} {c : ℝ≥0}
    (jac : Measure.map g μ = c • volume) {u : Chart ≃L[ℝ] Chart}
    (pres : MeasurePreserving u) :
    Measure.map (g.trans u.toHomeomorph) μ = c • volume := by
  change Measure.map (u ∘ g) μ = _
  rw [← Measure.map_map pres.measurable g.continuous.measurable,jac,
    Measure.map_smul,pres.map_eq]
  exact pres.measurable.aemeasurable

end Tangential

open Tangential
namespace ChordFrame
variable {n : X} (F : ChordFrame n) (e : Frame) (D : Set X) {s l : ℝ}

/-- This Jacobian is independent of the chosen physical origin. -/
theorem translated_linear_map (ps : 0 < s) (pl : 0 < l) (o : E) :
    Measure.map ((Homeomorph.subRight o).trans (F.linear e ps pl).toHomeomorph) volume =
      (jac e * NNReal.mk (s⁻¹*l) (by positivity)) • volume := by
  change Measure.map (F.linear e ps pl ∘ (fun x => x-o)) volume = _
  have sub := measurePreserving_sub_right (volume : Measure E) o
  rw [← Measure.map_map (F.linear e ps pl).continuous.measurable sub.measurable,
    sub.map_eq,F.linear_map]

end ChordFrame
end Matheron.Contact
