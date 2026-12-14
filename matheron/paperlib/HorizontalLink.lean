import HorizontalLaw
import SixFrontier

open Set Module MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base} {C F : Set Base}
    {r s : Base → ℝ}

/-- Horizontal testing removes both centre maps, even if neither has any
affine coordinate. The same side passes both moment tests. -/
theorem two_even_of_sections
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (a : AmbiguousSplit K L P Q)
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    (c : Template C) (d : Template F) (H : Sections P p z C r) (J : Sections Q q z F s)
    (cr : ContinuousOn r (p '' P)) (cs : ContinuousOn s (q '' Q))
    (vr : Varies (p '' P) r) (vs : Varies (q '' Q) s) :
    TwoEven (p '' P) r ∨ TwoEven (q '' Q) s := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure (Base × Base)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure Chart).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨e,he,_,_⟩ := summand_chart kp kq iz
  obtain ⟨x,hx⟩ := hK.full.mono interior_subset
  rw [a.sum] at hx
  obtain ⟨u,hu,w,hw,_⟩ := hx
  obtain ⟨b,reg,law⟩ := area_law c d
  have k := a.left.1.image p.continuous_of_finiteDimensional
  have l := a.right.1.image q.continuous_of_finiteDimensional
  have ns : ContinuousOn (fun x => s (-x)) (q '' (-Q)) := by
    rw [image_neg]
    exact cs.comp continuous_neg.continuousOn (fun {_} hx => hx)
  have plus := sections_transform a.left.1 a.right.1 H J cr cs law he
    (constant_on_summand kq hu) (constant_on_summand kp hw)
  have minus := sections_transform a.left.1 a.right.1.neg H (J.neg d) cr ns law he
    (constant_on_summand kq hu)
    (constant_on_summand (by rw [Mean.dir_neg];exact kp) (neg_mem_neg.mpr hw))
  rw [← a.sum] at plus
  rw [← sub_eq_add_neg P Q,← a.diff,image_neg] at minus
  simp_rw [opposed l s] at minus
  apply alternate k l cr cs vr vs reg
  intro f g
  have t := (affine_iff hK hL e ((p w,q u),0) ((p (-w),q u),0)).mp eq (diagonal f g 0)
  have neg : -diagonal f g 0 = diagonal (-f) (-g) 0 := by
    apply ContinuousLinearMap.ext
    intro x
    simp [diagonal,add_comm]
  unfold Fibre.pair at t
  rw [neg,plus,plus,minus,minus,neg_neg] at t
  exact t

end Matheron.Fibre.Modes.Horizontal
