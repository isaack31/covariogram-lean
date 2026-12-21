import SweepFrame
import SlabIncline
import EndCoordinates

/-! A chart at the chosen contact. The drift uses the shear in the
base chart before the oscillatory direction is inclined. -/
open Set MeasureTheory Matheron.Boundary
open scoped RealInnerProductSpace NNReal
noncomputable section
namespace Matheron.Contact.ArcChart
open Matheron.Contact.Tangential
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

variable (A : ArcChart) (K : Set E) (e : Frame) {h l : ℝ}

def sweepChord : ChordFrame (A.e 1) := by
  have m : MeasurePreserving A.e.repr.toMeasurableEquiv := A.e.repr.measurePreserving
  have mp := (m.trans (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 2))).trans (volume_preserving_finTwoArrow ℝ)
  refine ⟨A.e,_,rfl,mp,?_⟩
  intro y
  change ((A.e.repr y) 0,(A.e.repr y) 1) = _
  rw [A.e.repr_apply_apply,A.e.repr_apply_apply]

def sweepOrigin : E := e.symm (A.p,0)

def obliqueLinear (ph : 0 < h) (pl : 0 < l) (t : ℝ) : E ≃L[ℝ] Chart :=
  ((A.sweepChord.linear e (inv_pos.mpr ph) pl).trans (drift (A.q*h/l))).trans (incline t)

def obliqueChange (ph : 0 < h) (pl : 0 < l) (t : ℝ) : E ≃ₜ Chart :=
  (Homeomorph.subRight (A.sweepOrigin e)).trans (A.obliqueLinear e ph pl t).toHomeomorph

def oblique (ph : 0 < h) (pl : 0 < l) (t : ℝ) (v : V) (b : ℂ) : SlabChart :=
  ⟨A.obliqueChange e ph pl t '' K,
    ((v + b • baseAxis e (A.e 1)).comp
      (A.obliqueLinear e ph pl t).symm.toContinuousLinearMap).toContinuousAffineMap⟩

theorem obliqueChange_apply (ph : 0 < h) (pl : 0 < l) (t : ℝ) (x : E) :
    A.obliqueChange e ph pl t x =
      (A.depth (e x).1/h - t*(A.abscissa (e x).1/l),
        packFive (A.abscissa (e x).1/l,(e x).2)) := by
  have loc : e (x-A.sweepOrigin e) = ((e x).1-A.p,(e x).2) := by
    rw [map_sub,sweepOrigin,e.apply_symm_apply]
    exact Prod.ext rfl (sub_zero (e x).2)
  have dep : -h⁻¹ * ⟪A.e 1,(e x).1-A.p⟫ = A.depth (e x).1/h := by
    simp only [ArcChart.depth,inner_sub_right,div_eq_mul_inv]
    ring
  have ab : l⁻¹*⟪A.e 0,(e x).1-A.p⟫ + A.q*h/l*(A.depth (e x).1/h) =
      A.abscissa (e x).1/l := by
    unfold ArcChart.abscissa
    field_simp
  change incline t (drift (A.q*h/l)
    (A.sweepChord.linear e (inv_pos.mpr ph) pl (x-A.sweepOrigin e))) = _
  rw [ChordFrame.linear_apply,loc]
  change incline t (drift (A.q*h/l)
    (-h⁻¹*⟪A.e 1,(e x).1-A.p⟫,packFive (l⁻¹*⟪A.e 0,(e x).1-A.p⟫,(e x).2))) = _
  rw [dep,drift_pack,ab,incline_pack]

theorem oblique_map (ph : 0 < h) (pl : 0 < l) (t : ℝ) :
    Measure.map (A.obliqueChange e ph pl t) volume =
      (ChordFrame.jac e * NNReal.mk (h*l) (mul_pos ph pl).le) • volume := by
  have m := A.sweepChord.translated_linear_map e (inv_pos.mpr ph) pl (A.sweepOrigin e)
  have eq : NNReal.mk ((h⁻¹)⁻¹*l) (by positivity) = NNReal.mk (h*l) (mul_pos ph pl).le := by
    ext
    simp
  rw [eq] at m
  have moved := chart_map_trans m (drift_preserving (A.q*h/l))
  have tilted := chart_map_trans moved (incline_preserving t)
  exact tilted

theorem oblique_exponent (ph : 0 < h) (pl : 0 < l) (t : ℝ) (v : V) (b : ℂ) (x : E) :
    (A.oblique K e ph pl t v b).exponent (A.obliqueChange e ph pl t x) =
      v (x-A.sweepOrigin e) - b * (A.depth (e x).1:ℂ) := by
  let g := A.obliqueLinear e ph pl t
  change (v + b • baseAxis e (A.e 1)) (g.symm (g (x-A.sweepOrigin e))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have d : ⟪A.e 1,(e (x-A.sweepOrigin e)).1⟫ = -A.depth (e x).1 := by
    rw [map_sub,sweepOrigin,e.apply_symm_apply,Prod.fst_sub,ArcChart.depth,← inner_neg_right,neg_sub]
  change v (x-A.sweepOrigin e) + b * (⟪A.e 1,(e (x-A.sweepOrigin e)).1⟫:ℂ) = _
  rw [d,Complex.ofReal_neg,mul_neg]
  exact (sub_eq_add_neg _ _).symm

theorem oblique_shape (ph : 0 < h) (pl : 0 < l) (t : ℝ) (v : V) (b : ℂ) (hk : Body K) :
    IsCompact (A.oblique K e ph pl t v b).body ∧ Convex ℝ (A.oblique K e ph pl t v b).body := by
  refine ⟨hk.compact.image (A.obliqueChange e ph pl t).continuous,?_⟩
  have tr : Convex ℝ ((fun x => x-A.sweepOrigin e) '' K) := by
    simpa only [sub_eq_add_neg,add_comm] using hk.convex.translate (-(A.sweepOrigin e))
  have cv := tr.linear_image (A.obliqueLinear e ph pl t).toLinearEquiv.toLinearMap
  rw [image_image] at cv
  exact cv

theorem oblique_coordinates (ph : 0 < h) (pl : 0 < l) (t : ℝ) (v : V) (b : ℂ) {z : V}
    (link : z = sweepAxis e A v b h l t) :
    (A.oblique K e ph pl t v b).Coordinates K z (A.sweepOrigin e)
      (((ChordFrame.jac e : ℝ)*h*l)⁻¹) := by
  refine ⟨A.obliqueChange e ph pl t,_,rfl,A.oblique_map e ph pl t,?_,?_⟩
  · rw [NNReal.coe_mul,NNReal.coe_mk,← mul_assoc (ChordFrame.jac e : ℝ) h]
    exact inv_mul_cancel₀ (mul_pos (mul_pos (ChordFrame.jac_pos e) ph) pl).ne'
  intro x _
  rw [link,A.oblique_exponent,A.obliqueChange_apply]
  exact sweepAxis_phase e A v b h l t x

end Matheron.Contact.ArcChart
