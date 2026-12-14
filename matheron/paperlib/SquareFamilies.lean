import SquareScale
import SquareSum

open Set Module
open scoped Pointwise
noncomputable section
namespace Matheron
open Fibre Fibre.Modes
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base}

theorem constant_on_summand (ker : LinearMap.ker p = directions Q)
    {a : E₆} (ha : a ∈ Q) (x) (hx : x ∈ Q) : p x = p a := by
  have h : x-a ∈ directions Q := Submodule.subset_span ⟨x,hx,a,ha,rfl⟩
  rwa [← ker,LinearMap.mem_ker,map_sub,sub_eq_zero] at h

private theorem centred {X : Type} [AddCommGroup X] {D : Set X} (s : X)
    (h : ∀ x ∈ D, s-x ∈ D) : HasCentre D :=
  ⟨s,fun x => ⟨h x,fun hx => sub_sub_cancel s x ▸ h _ hx⟩⟩

theorem projected_source (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (ker : LinearMap.ker p = directions Q)
    (sur : Function.Surjective p) (asym : ¬ HasCentre ((directions Q).mkQ '' K))
    (l : E₆ →ₗ[ℝ] ℝ) : Source ((p.prod l) '' P) := by
  obtain ⟨x,hx⟩ := hK.full.mono interior_subset
  rw [sum] at hx
  obtain ⟨_,_,a,ha,_⟩ := hx
  have same := constant_on_summand ker ha
  refine ⟨k.image (p.prod l).continuous_of_finiteDimensional,v.linear_image _,?_,?_⟩
  · have op : IsOpenMap (fun x => p x - p a) :=
      (Homeomorph.subRight (p a)).isOpenMap.comp (p.isOpenMap_of_finiteDimensional sur)
    apply (hK.full.image (fun x => p x - p a)).mono
    apply (op.image_interior_subset K).trans
    apply interior_mono
    rw [sum]
    rintro _ ⟨_,⟨u,hu,w,hw,rfl⟩,rfl⟩
    exact ⟨_,⟨u,hu,rfl⟩,by simp [map_add,same w hw]⟩
  · rintro ⟨c,hc⟩
    obtain ⟨b,hb⟩ := sur c.1
    apply asym
    refine centred ((directions Q).mkQ (b+a+a)) ?_
    rw [sum]
    rintro _ ⟨_,⟨u,hu,w,hw,rfl⟩,rfl⟩
    obtain ⟨y,hy,ey⟩ := (hc _).mp (mem_image_of_mem (p.prod l) hu)
    have j : p y = c.1 - p u := congrArg Prod.fst ey
    refine ⟨y+w,⟨y,hy,w,hw,rfl⟩,?_⟩
    rw [← map_sub,← sub_eq_zero,← map_sub]
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ,← ker,LinearMap.mem_ker]
    simp only [map_add,map_sub,same w hw,hb,j]
    abel

/-- Horizontal projections and any injective coordinate system on the
common plane give joint coordinates on the ambient space. -/
theorem summand_chart
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype)) :
    ∃ e : E₆ ≃ₗ[ℝ] Chart, (∀ u, e u = ((p u,q u),z u)) ∧
      Function.Surjective p ∧ Function.Surjective q := by
  have i : Function.Injective ((p.prod q).prod z) := by
    intro x y he
    have split : ((p x,q x),z x) = ((p y,q y),z y) := he
    rw [Prod.mk.injEq,Prod.mk.injEq] at split
    have w : x-y ∈ (directions P ⊓ directions Q : Submodule ℝ E₆) := by
      rw [← kp,← kq]
      exact ⟨LinearMap.mem_ker.mpr (by rw [map_sub,split.1.2,sub_self]),
        LinearMap.mem_ker.mpr (by rw [map_sub,split.1.1,sub_self])⟩
    have j : (⟨x-y,w⟩ : ↥(directions P ⊓ directions Q : Submodule ℝ E₆)) = 0 :=
      iz (show z (x-y) = z 0 by rw [map_sub,split.2,sub_self,map_zero])
    exact sub_eq_zero.mp (congrArg Subtype.val j)
  let e : E₆ ≃ₗ[ℝ] Chart := LinearEquiv.ofInjectiveOfFinrankEq ((p.prod q).prod z) i
    (by simp [Chart,Base,finrank_prod])
  have sp : Function.Surjective p := by
    intro x
    obtain ⟨u,hu⟩ := e.surjective ((x,0),0)
    exact ⟨u,congrArg (fun w : Chart => w.1.1) hu⟩
  have sq : Function.Surjective q := by
    intro y
    obtain ⟨u,hu⟩ := e.surjective ((0,y),0)
    exact ⟨u,congrArg (fun w : Chart => w.1.2) hu⟩
  exact ⟨e,fun _ => rfl,sp,sq⟩

/-- Two families of sections in a common coordinate system on the
intersection plane. The other coordinates can differ on the two
summands. No identities on K, L in transformed coordinates are inputs. -/
theorem productPair_of_families
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (a : AmbiguousSplit K L P Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    (ap : ¬ HasCentre ((directions Q).mkQ '' K))
    (aq : ¬ HasCentre ((directions P).mkQ '' K))
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    (F : Family P p z) (G : Family Q q z) :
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
  have h := F.squareData G he
    (constant_on_summand kq hu) (constant_on_summand kp hw)
  rw [← a.sum,← a.diff] at h
  obtain ⟨alt,prod⟩ := productPair_of_squares hK hL eq bad a.sum a.left.1 a.left.2.1
    a.right.1 a.right.2.1 dp dq kp kq f g
    (projected_source hK a.sum a.left.1 a.left.2.1 kp sp ap _)
    (projected_source hK (a.sum.trans (add_comm _ _)) a.right.1 a.right.2.1 kq sq aq _) e _ _ h
  refine ⟨?_,prod⟩
  rw [← F.base,← G.base]
  simpa only [forall_mem_image] using alt

end Matheron
