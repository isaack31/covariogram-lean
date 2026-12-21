import ThickChart
import SingleContact

/-! A rank-four summand has a full fibre in the two-dimensional overlap. -/
open Set MeasureTheory Filter Module
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
variable {K P Q : Set E} {p : E →ₗ[ℝ] X}
variable {q : E →ₗ[ℝ] ↥(commonPlane P Q)} {C T : Set ↥(commonPlane P Q)}

theorem thick_convex (v : Convex ℝ P) (vc : Convex ℝ C) :
    Convex ℝ (thickChart P p q C) := by
  let L : (E × ↥(commonPlane P Q)) →ₗ[ℝ] (X × ↥(commonPlane P Q)) :=
    (p.comp (LinearMap.fst ℝ E _)).prod
      ((q.comp (LinearMap.fst ℝ E _)) + LinearMap.snd ℝ E _)
  exact (v.prod vc).linear_image L

theorem thick_interior (hK : Body K) (sum : K = P+Q)
    (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (dim : finrank ℝ (commonPlane P Q) = 2)
    (ker : LinearMap.ker p = directions Q) (ret : ∀ z : commonPlane P Q, q z = z)
    (nc : C.Nonempty) :
    ∃ y ∈ Prod.fst '' (thickChart P p q C), (interior (sliceAt (thickChart P p q C) y)).Nonempty := by
  have n : P.Nonempty := by
    obtain ⟨x,hx⟩ := hK.full.mono interior_subset
    rw [sum] at hx
    obtain ⟨w,hw,_⟩ := hx
    exact ⟨w,hw⟩
  have dp : finrank ℝ (directions P) = 4 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (directions P) (directions Q)
    unfold commonPlane at dim
    rw [directions_sup_of_sum hK sum,finrank_top,finrank_euclideanSpace_fin,dim,dq] at h
    omega
  let R := p.prod q
  have full : (interior (R '' P)).Nonempty := by
    rw [(v.linear_image R).interior_nonempty_iff_affineSpan_eq_top]
    have hn : (affineSpan ℝ (R '' P) : Set (X × ↥(commonPlane P Q))).Nonempty :=
      (n.image R).mono (subset_affineSpan ℝ _)
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty hn,direction_affineSpan]
    let m := R.comp (directions P).subtype
    have inj : Function.Injective m := by
      intro x y he
      have ep : p x = p y := congrArg Prod.fst he
      have eq : q x = q y := congrArg Prod.snd he
      have mem : (x:E)-y ∈ directions Q := by
        rw [← ker,LinearMap.mem_ker,map_sub,ep,sub_self]
      let z : commonPlane P Q := ⟨(x:E)-y,(directions P).sub_mem x.property y.property,mem⟩
      have zz : z = 0 := by
        rw [← ret z]
        change q ((x:E)-y) = 0
        rw [map_sub,eq,sub_self]
      exact Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val zz))
    let g : directions P ≃ₗ[ℝ] (X × ↥(commonPlane P Q)) :=
      LinearEquiv.ofInjectiveOfFinrankEq m inj (by rw [finrank_prod,dp,dim,finrank_euclideanSpace_fin])
    have incl : directions P ≤ (vectorSpan ℝ (R '' P)).comap R := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      rw [SetLike.mem_coe,Submodule.mem_comap,map_sub]
      exact vsub_mem_vectorSpan ℝ (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    apply top_unique
    intro w _
    obtain ⟨x,rfl⟩ := g.surjective w
    exact incl x.property
  obtain ⟨⟨y,z⟩,hz⟩ := full
  obtain ⟨b,hb⟩ := nc
  have sub : (fun w : commonPlane P Q => (y,w-b)) ⁻¹' interior (R '' P) ⊆
      sliceAt (thickChart P p q C) y := by
    intro w hw
    obtain ⟨x,hx,he⟩ := interior_subset (show (y,w-b) ∈ interior (R '' P) from hw)
    change (p x,q x) = (y,w-b) at he
    obtain ⟨ep,eq⟩ := Prod.mk.inj he
    refine ⟨(x,b),⟨hx,hb⟩,?_⟩
    change (p x,q x+b) = (y,w)
    rw [ep,eq,sub_add_cancel]
  have mem : z+b ∈ interior (sliceAt (thickChart P p q C) y) := by
    apply interior_maximal sub (isOpen_interior.preimage (by fun_prop))
    simpa using hz
  have h : z+b ∈ sliceAt (thickChart P p q C) y := interior_subset mem
  exact ⟨y,⟨(y,z+b),h,rfl⟩,z+b,mem⟩

end Matheron.Boundary
