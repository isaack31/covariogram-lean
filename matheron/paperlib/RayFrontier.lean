import SupportPoint
import BoxContacts
import PositiveLimits

/-! The finite-ray test forces the four-vertex alternative on a single
grid of sections. First variation and the contact areas exclude its cases. -/

open Set Matheron.FourRays Matheron.Boundary Matheron.Liu Matheron.Contact Matheron.Mean
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron
open DoubleTilt Contact.Facet
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {K L : Set E₆}

/-- Both direction tests for the selected split. No expansion or
choice of angular density is assumed in this statement. -/
theorem direction_tests_of_overlap (hK : Body K) (hL : Body L)
    {a b : C(E₆,ℝ)} (plane : PlaneOverlap K L (summand a) (summand b)) :
    DirectionTest K (-L) a ∧ DirectionTest K L b := by
  obtain ⟨split,da,db,_,na,nb,_⟩ := plane
  have rev : -L = summand b - summand a := by
    rw [split.diff,sub_eq_add_neg,neg_add,neg_neg,add_comm,sub_eq_add_neg]
  have sum := split.sum.trans (add_comm _ _)
  exact ⟨direction_of_asymmetric_quotient hK (reflected_body hL) sum rev
    split.right.1 split.right.2.1 da nb,
    direction_of_asymmetric_quotient hK hL split.sum split.diff
      split.left.1 split.left.2.1 db na⟩

/-- In the remaining overlap, the two entire factors and one choice
of origins give a common grid. The polygon test applies simultaneously
to all sums of two nonpoint sections in this grid. -/
theorem classification_six_of_polygon_rays (hK : Body K) (hL : Body L)
    (polygon : PolygonRayTest) :
    (covariogram K = covariogram L ∧ ¬ Equivalent K L) ↔ SixProducts K L := by
  apply classification_six_of_contact_areas hK hL
    (fun _ _ _ _ rem _ => direction_tests_of_overlap hK hL rem.prior.plane)
  intro eq bad r s f g k rem sel fac hk gf gg expandF expandG lines rev _ _ areas outside
  exfalso
  have split := rem.prior.plane
  obtain ⟨sp,dr,ds,_,asymP,asymQ,_⟩ := rem.prior.plane
  have irred := rem.prior.no_removal hK hL eq bad
  obtain ⟨z,hz⟩ := hK.full.mono interior_subset
  rw [sp.sum] at hz
  obtain ⟨p,hp,q,hq,_⟩ := hz
  have uf := (expandF p hp).1
  have ug := (expandG q hq).1

  -- Both section laws and both comparisons use these same origins.
  obtain ⟨φ,A,B,ma,mb,ka,kb,chart,F,G,h⟩ :=
    centred_of_overlap hK hL fac split rem.prior.left hp hq uf ug
  have ra : LinearMap.ker (rowMap φ) = directions (summand s) := SetLike.ext fun z => ka z
  have rb : LinearMap.ker (colMap φ) = directions (summand r) := SetLike.ext fun z => kb z
  obtain ⟨U,V,H,t,u⟩ := track_grid hK sp.sum sp.left.1 sp.left.2.1 sp.right.1 sp.right.2.1
    dr ds A B ma mb ra rb h
  have first := plot_body hK sp.sum sp.left.1 sp.left.2.1 hp dr ds
    ra (σ := fibreMap φ) (by
      intro x hx a b
      apply φ.injective
      rw [map_zero]
      exact Prod.ext (Prod.ext a ((kb x).mpr hx)) b)
  have second := plot_body hK (sp.sum.trans (add_comm _ _)) sp.right.1 sp.right.2.1 hq
    ds dr rb (σ := fibreMap φ) (by
      intro x hx a b
      apply φ.injective
      rw [map_zero]
      exact Prod.ext (Prod.ext ((ka x).mpr hx) a) b)
  obtain ⟨U,V,H,t,u,law,revLaw⟩ := section_grid φ hK hL fac sp.sum sp.diff
    hp hq ka kb first second uf ug H t u
  have cmp := plot_comparison φ (sp.sum.trans (add_comm _ _)) ⟨p,hp⟩ hq ka kb
    asymQ second H.body irred.2
  let ψ := φ.trans ((LinearEquiv.prodComm ℝ X X).prodCongr
    (LinearEquiv.refl ℝ X)).toContinuousLinearEquiv
  have cmp' := plot_comparison ψ sp.sum ⟨q,hq⟩ hp kb ka asymP first
    (F := V) (T := U) (fun j i => by rw [add_comm]; exact H.body i j) irred.1
  have rows := ray_grid hK hL split sel.rates.sum fac hk gf gg uf ug ra rb chart H t u
  have cases := rows.remaining hK hL fac split rem.prior.common hp hq hk ma mb ka kb
    uf ug areas outside lines rev t u H
  have inside := rows.interior_side hK fac hk hq chart H t second

  -- A family of points is allowed in the four-vertex test. It is
  -- excluded separately by first variation.
  have pairs := rows.four_pairs_of_finite_axes hK fac hk H cases polygon
  obtain ⟨nu,nv,_⟩ := cases.finite_of_variation H
    (fun _ body sym bad => Profile.plane_test body sym bad)
  have left : UniformExpansion (recentered f p) (pencil (DoubleTilt.second φ)) := by
    refine restrict_expansion uf ?_
    intro w z hz
    rw [DoubleTilt.second,ContinuousLinearMap.adjoint_inner_left]
    change ⟪w,(φ z).1.2⟫ = 0
    rw [(kb z).mpr hz,inner_zero_right]
  have right : UniformExpansion (recentered g q) (pencil (DoubleTilt.first φ)) := by
    refine restrict_expansion ug ?_
    intro w z hz
    rw [DoubleTilt.first,ContinuousLinearMap.adjoint_inner_left]
    change ⟪w,(φ z).1.1⟫ = 0
    rw [(ka z).mpr hz,inner_zero_right]
  rcases rows.four_outcome hK fac hk left right H cases inside ⟨law,cmp⟩ ⟨revLaw,cmp'⟩ pairs
      with f0 | g0 | ⟨e,last⟩
  · exact nu f0
  · exact nv g0
  exact Rectangles.no_last_boxes hK split rem.prior.common hp hq ma mb ka kb
    areas lines rev t u e last

end Matheron
