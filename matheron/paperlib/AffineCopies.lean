import MomentCopies

open Set Module
open scoped Pointwise
noncomputable section
namespace Matheron
open Fibre Fibre.Modes
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base} {C D : Set Base}

private theorem copies_pair
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (a : AmbiguousSplit K L P Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    (ap : ¬ HasCentre ((directions Q).mkQ '' K)) (aq : ¬ HasCentre ((directions P).mkQ '' K))
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    {α β : ℝ} (F : Copies P p z C α) (G : Copies Q q z D β) :
    ((∀ x ∈ F.data.D, ∀ y ∈ F.data.D, F.data.r x = F.data.r y) ∨
      (∀ x ∈ G.data.D, ∀ y ∈ G.data.D, G.data.r x = G.data.r y)) ∧ ProductPair K L := by
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (directions P) (directions Q)
  rw [a.full,finrank_top,finrank_euclideanSpace_fin,dp,dq] at dim
  have d : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 2 := by omega
  obtain ⟨e,he,sp,sq⟩ := summand_chart kp kq iz
  have f := F.scaled kp d iz
  have g := G.scaled kq (by rw [inf_comm];exact d) (by rw [inf_comm];exact iz)
  obtain ⟨x,hx⟩ := hK.full.mono interior_subset
  rw [a.sum] at hx
  obtain ⟨u,hu,w,hw,_⟩ := hx
  obtain ⟨k,edges,law⟩ := Lift.kernel F.shape G.shape
  have plus := F.moments G law he (constant_on_summand kq hu) (constant_on_summand kp hw)
  have minus := F.moments G.neg law he (constant_on_summand kq hu)
    (constant_on_summand (by rw [Mean.dir_neg];exact kp) (neg_mem_neg.mpr hw))
  rw [← a.sum] at plus
  rw [← sub_eq_add_neg P Q,← a.diff] at minus
  obtain ⟨alt,prod⟩ := productPair_of_moments hK hL eq bad a.sum a.left.1 a.left.2.1
    a.right.1 a.right.2.1 dp dq kp kq f g
    (projected_source hK a.sum a.left.1 a.left.2.1 kp sp ap _)
    (projected_source hK (a.sum.trans (add_comm _ _)) a.right.1 a.right.2.1 kq sq aq _)
    e _ _ F.centre G.centre F.intervals G.intervals edges plus minus
  refine ⟨?_,prod⟩
  rw [← F.base,← G.base]
  simpa only [forall_mem_image] using alt

/-- Two possibly different homothetic families. The shapes are arbitrary
centred planar bodies normalized to height range [-2,2]. Only one
coordinate of the two centre maps is assumed affine. The scale functions
carry no regularity, positivity away from zero or variation assumptions. -/
theorem productPair_of_affine_copies
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (a : AmbiguousSplit K L P Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    (ap : ¬ HasCentre ((directions Q).mkQ '' K)) (aq : ¬ HasCentre ((directions P).mkQ '' K))
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    {r s : Base → ℝ} (H : AffineCopies P p z C r) (J : AffineCopies Q q z D s) :
    ((∀ x ∈ p '' P, ∀ y ∈ p '' P, r x = r y) ∨
      (∀ x ∈ q '' Q, ∀ y ∈ q '' Q, s x = s y)) ∧ ProductPair K L := by
  obtain ⟨c,f,α,h⟩ := H
  obtain ⟨d,g,β,j⟩ := J
  let l := f.comp p + g.comp q
  obtain ⟨x,hx⟩ := hK.full.mono interior_subset
  rw [a.sum] at hx
  obtain ⟨u,hu,w,hw,_⟩ := hx
  have hp (t) (ht : t ∈ P) : l t = f (p t) + g (q u) :=
    congrArg (fun y => f (p t) + g y) (constant_on_summand kq hu t ht)
  have hq (t) (ht : t ∈ Q) : l t = g (q t) + f (p w) := by
    change f (p t) + g (q t) = _
    rw [constant_on_summand kp hw _ ht,add_comm]
  obtain ⟨F,fr⟩ := shear_copies a.left.1 a.left.2.1 c f l _ hp h
  obtain ⟨G,gs⟩ := shear_copies a.right.1 a.right.2.1 d g l _ hq j
  let W := directions P ⊓ directions Q
  have same : (shear z l).comp W.subtype = z.comp W.subtype := by
    apply LinearMap.ext
    intro t
    have ep : p t = 0 := LinearMap.mem_ker.mp (kp.symm ▸ t.property.2)
    have eq' : q t = 0 := LinearMap.mem_ker.mp (kq.symm ▸ t.property.1)
    change z t - (LinearMap.inl ℝ ℝ ℝ) (f (p t) + g (q t)) = z t
    rw [ep,eq',map_zero,map_zero,add_zero,map_zero,sub_zero]
  obtain ⟨alt,prod⟩ := copies_pair hK hL eq bad a dp dq ap aq kp kq
    (z := shear z l) (by rw [same];exact iz) F G
  refine ⟨?_,prod⟩
  rw [F.base,G.base]
  rcases alt with m|m
  · exact .inl fun x i y t => (fr x i).symm.trans ((m _ i _ t).trans (fr y t))
  · exact .inr fun x i y t => (gs x i).symm.trans ((m _ i _ t).trans (gs y t))

end Matheron
