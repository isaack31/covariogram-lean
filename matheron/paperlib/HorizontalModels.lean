import HorizontalMean
import HorizontalSeparation

open Filter Set Metric MeasureTheory Module ConvexBody
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal
open Matheron.Mean

local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base} {C F : Set Base}
    {r s : Base → ℝ}

theorem Sections.recenter (H : Sections P p z C r) (c : Model C) (h : HasCentre C) :
    ∃ T, Template T ∧ Sections P p z T r := by
  obtain ⟨a,ha⟩ := h
  let m := (1/2 : ℝ) • a
  have twice : m+m = a := by rw [← add_smul];norm_num
  let T := {-m} + C
  have sym : -T = T := by
    have cl (u : Base) (hu : u ∈ T) : -u ∈ T := by
      obtain ⟨d,hd,w,hw,rfl⟩ := hu
      refine ⟨-m,rfl,a-w,(ha w).mp hw,?_⟩
      rw [mem_singleton_iff.mp hd]
      change -m + (a-w) = -(-m+w)
      rw [← twice]
      abel
    exact Set.ext fun x => ⟨fun h => neg_neg x ▸ cl (-x) h,cl x⟩
  have full : (interior T).Nonempty := by
    have eq : T = (Homeomorph.addLeft (-m)) '' C := by unfold T;rw [singleton_add];rfl
    rw [eq,← Homeomorph.image_interior]
    exact c.full.image _
  refine ⟨T,⟨isCompact_singleton.add c.compact,(convex_singleton _).add c.convex,full,sym⟩,?_⟩
  intro x hx
  obtain ⟨n,d,e⟩ := H x hx
  have tr : r x • T = {-(r x • m)} + r x • C := by
    change (fun u : Base => r x • u) '' ({-m}+C) =
      {-(r x • m)} + ((fun u : Base => r x • u) '' C)
    rw [singleton_add,singleton_add,image_image,image_image]
    simp only [smul_add,smul_neg]
  refine ⟨n,d+r x • m,?_⟩
  rw [tr,← add_assoc,singleton_add_singleton,add_neg_cancel_right,e]

/-- For the selected split the two templates may initially be arbitrary.
Their centres are conclusions of the first-variation calculation. -/
theorem balanced_alternative
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (a : AmbiguousSplit K L P Q)
    (ap : ¬ HasCentre ((directions Q).mkQ '' K)) (aq : ¬ HasCentre ((directions P).mkQ '' K))
    (ak : Mean.Balanced K P Q) (al : Mean.Balanced L P Q)
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    (c : Model C) (d : Model F) (H : Sections P p z C r) (J : Sections Q q z F s)
    (cr : ContinuousOn r (p '' P)) (cs : ContinuousOn s (q '' Q)) :
    HasCentre C ∧ HasCentre F ∧
    ((((∀ x ∈ p '' P, ∀ y ∈ p '' P, r x = r y) ∨
      (∀ x ∈ q '' Q, ∀ y ∈ q '' Q, s x = s y)) ∧ ProductPair K L) ∨
      PlanarCase (p '' P) r ∨ PlanarCase (q '' Q) s) := by
  let e : Base ≃ₗ[ℝ] Plane := LinearEquiv.ofFinrankEq _ _ (by simp [Base,Plane,finrank_prod])
  let t := Frame.of_maps p q (e.toLinearMap.comp z) kp kq (e.injective.comp iz)
  have sum := a.sum.trans (add_comm _ _)
  obtain ⟨A,u⟩ := t.sheets hK a.sum a.left.1 a.left.2.1
  obtain ⟨B,v⟩ := t.swap.sheets hK sum a.right.1 a.right.2.1
  have pair := mean_pair hK hL a ak al t u v
  obtain ⟨_,_,sp,sq⟩ := summand_chart kp kq iz
  have dim := (chart_ranks a kp kq sp sq).2.2
  have full := (projected_source hK a.sum a.left.1 a.left.2.1 kp sp ap 0).full
  have other := (projected_source hK sum a.right.1 a.right.2.1 kq sq aq 0).full
  rw [image_image] at full other
  have ch := H.hasCentre c e u pair.evenLeft
    (H.positive_mean (c.full.mono interior_subset) a.left.1 a.left.2.1 full kp dim iz cr)
  have dh := J.hasCentre d e v pair.evenRight
    (J.positive_mean (d.full.mono interior_subset) a.right.1 a.right.2.1 other kq
      (by rw [inf_comm];exact dim) (by rw [inf_comm];exact iz) cs)
  obtain ⟨_,c',H'⟩ := H.recenter c ch
  obtain ⟨_,d',J'⟩ := J.recenter d dh
  exact ⟨ch,dh,planar_alternative hK hL eq bad a ap aq kp kq iz c' d' H' J' cr cs⟩

/-- From a hypothetical failure alone, select summands for which every
continuous homothetic description forces a planar obstruction. -/
theorem horizontal_frontier (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (fail : ¬ ProductPair K L) :
    ∃ P Q, PlaneOverlap K L P Q ∧ Nonempty (Mean.Frame P Q) ∧
      ∀ p q z : E₆ →ₗ[ℝ] Base, LinearMap.ker p = directions Q → LinearMap.ker q = directions P →
        Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype) →
        ∀ C F r s, Model C → Model F → Sections P p z C r → Sections Q q z F s →
          ContinuousOn r (p '' P) → ContinuousOn s (q '' Q) →
          HasCentre C ∧ HasCentre F ∧ (PlanarCase (p '' P) r ∨ PlanarCase (q '' Q) s) := by
  obtain ⟨P,Q,plane,k,l⟩ := Mean.balanced_frontier hK hL eq bad fail
  refine ⟨P,Q,plane,Frame.exists_frame plane,?_⟩
  obtain ⟨a,_,_,_,ap,aq,_⟩ := plane
  intro p q z kp kq iz C F r s c d H J cr cs
  obtain ⟨hc,hd,alt⟩ := balanced_alternative hK hL eq bad a ap aq k l kp kq iz c d H J cr cs
  exact ⟨hc,hd,alt.resolve_left (fun u => fail u.2)⟩

end Matheron.Fibre.Modes.Horizontal
