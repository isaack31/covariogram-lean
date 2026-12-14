import AuxiliaryProduct
import TriangleMix

open Set Module
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre

local notation "Plane" => ℝ × ℝ
local notation "W" => (Plane × ℝ) × ℝ

variable {A : Set (Plane × ℝ)}

/-- A product with a closed segment, possibly a point, sheared in the vertical coordinate. -/
def Prism (A : Set (Plane × ℝ)) : Prop :=
  ∃ (l : Plane →ₗ[ℝ] ℝ) (I : Set ℝ), HasCentre I ∧
    ∀ x z, (x,z) ∈ A ↔ x ∈ Prod.fst '' A ∧ z - l x ∈ I

private theorem orient (a : Source A) (m : Match A triangle) :
    ∃ e : W ≃ₗ[ℝ] (Plane × Plane),
      Mix (proj e) (left ℝ '' A) ∧ ∀ s z : ℝ, proj e ((0,s),z) = 0 := by
  obtain ⟨e,h,t⟩ := test_mix a triangle_body m
  have id (p) : proj e (proj e p) = proj e p := by
    apply e.injective
    rw [proj_apply,proj_apply]
  rcases triangle_mix id t with zero|one
  · exact ⟨e,h,zero⟩
  let d := e.trans (LinearEquiv.prodComm ℝ Plane Plane)
  have he : proj d = LinearMap.id - proj e := by
    apply LinearMap.ext
    intro p
    apply d.injective
    rw [proj_apply,LinearMap.sub_apply,LinearMap.id_apply,map_sub]
    change ((e p).2,0) = ((e p).2,(e p).1) - ((e (proj e p)).2,(e (proj e p)).1)
    rw [proj_apply]
    simp
  refine ⟨d,he.symm ▸ h.complement,fun s z => ?_⟩
  rw [he,LinearMap.sub_apply,LinearMap.id_apply,one,sub_self]

private def base : Plane →ₗ[ℝ] W :=
  (LinearMap.inl ℝ _ _).comp (LinearMap.inl ℝ _ _)

/-- The triangle occupies an entire factor plane. The other projection
therefore preserves the two horizontal coordinates. -/
private theorem preserve (e : W ≃ₗ[ℝ] (Plane × Plane))
    (kill : ∀ s z : ℝ, proj e ((0,s),z) = 0) (p : W) :
    (proj e p).1.1 = p.1.1 := by
  let f := (LinearMap.fst ℝ Plane Plane).comp (e.toLinearMap.comp base)
  have eq (w : W) : f w.1.1 = (e w).1 := by
    have hz : (e ((0,w.1.2),w.2)).1 = 0 := by
      have h := proj_apply e ((0,w.1.2),w.2)
      rw [kill,map_zero] at h
      exact (congrArg Prod.fst h).symm
    have he : base w.1.1 + ((0,w.1.2),w.2) = w := by simp [base]
    change (e (base w.1.1)).1 = _
    conv => rhs; rw [← he,map_add,Prod.fst_add,hz,add_zero]
  have sur : Function.Surjective f := fun y => ⟨(e.symm (y,0)).1.1,
    by rw [eq,e.apply_symm_apply]⟩
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr sur
  apply inj
  rw [eq,eq,proj_apply]

theorem segment_centre {I : Set ℝ} (c : IsCompact I) (v : Convex ℝ I)
    (n : I.Nonempty) : HasCentre I := by
  have h := eq_Icc_csInf_csSup_of_connected_bdd_closed
    (show IsConnected I from ⟨n,v.isPreconnected⟩) c.bddBelow c.bddAbove c.isClosed
  apply centre_of_closed (sInf I + sSup I)
  intro x hx
  rw [h] at hx
  apply h.ge
  obtain ⟨l,r⟩ := hx
  constructor <;> linarith

/-- After a single linear shear all nonempty vertical fibres agree. -/
theorem prism (a : Source A) (m : Match A triangle) : Prism A := by
  obtain ⟨e,mix,kill⟩ := orient a m
  let l := (LinearMap.snd ℝ _ _).comp ((proj e).comp base)
  let f := (LinearMap.snd ℝ Plane ℝ) - l.comp (LinearMap.fst ℝ Plane ℝ)
  obtain ⟨_,⟨w,hw,_⟩⟩ := a.full.mono interior_subset
  have n : A.Nonempty := ⟨w,hw⟩
  refine ⟨l,f '' A,segment_centre (a.compact.image f.continuous_of_finiteDimensional)
    (a.convex.linear_image f) (n.image f),fun x z => ⟨fun h =>
    ⟨⟨(x,z),h,rfl⟩,⟨(x,z),h,rfl⟩⟩,?_⟩⟩
  rintro ⟨⟨⟨y,u⟩,hy,hx⟩,⟨⟨b,v⟩,hb,hz⟩⟩
  change y = x at hx
  subst y
  change v - l b = z - l x at hz
  have R (y : Plane) (t : ℝ) : proj e (left ℝ (y,t)) = proj e (base y) := by
    rw [show left ℝ (y,t) = base y + ((0,0),t) by simp [left,base],
      map_add,kill,add_zero]
  obtain ⟨⟨c,r⟩,hc,h⟩ := mix _ ⟨_,hy,rfl⟩ _ ⟨_,hb,rfl⟩
  rw [map_sub,R,R] at h
  have ec := congrArg (fun p : W => p.1.1) h
  change c = b + ((proj e (base x)).1.1 - (proj e (base b)).1.1) at ec
  rw [preserve e kill,preserve e kill] at ec
  change c = b + (x-b) at ec
  have er := congrArg Prod.snd h
  change r = v + (l x - l b) at er
  rwa [show c = x by rw [ec]; abel,show r = z by linarith] at hc

end Matheron.Fibre
