import GenericContacts
import ThickChart

/-! Transport contained and exact copies from the four-dimensional
fibre coordinates to the thickened section in the common plane. -/
open Set Filter MeasureTheory Module Matheron.Contact Matheron.Boundary
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Liu

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

variable {K P Q : Set E} {e : Frame} {T : Set Y} {C : Set ↥(commonPlane P Q)}
  {q : E →ₗ[ℝ] ↥(commonPlane P Q)}

def frameBase (e : Frame) : E →ₗ[ℝ] X :=
  (LinearMap.fst ℝ X Y).comp e.toLinearEquiv.toLinearMap

def frameFibre (e : Frame) {W : Submodule ℝ E} (q : E →ₗ[ℝ] W) : Y →ₗ[ℝ] W :=
  q.comp (e.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ X Y))

theorem thick_copy {x : X} {s : Y} (sub : (fun t => t-s) '' T ⊆ sec4 (e '' P) x)
    (q : E →ₗ[ℝ] ↥(commonPlane P Q)) (C : Set ↥(commonPlane P Q)) :
    let U := Boundary.shifted (frameFibre e q '' T + C) (frameFibre e q s - q (e.symm (x,0)))
    let R := sliceAt (thickChart P (frameBase e) q C) x
    U ⊆ R ∧ (sec4 (e '' P) x = (fun t => t-s) '' T → R = U) := by
  let L := frameFibre e q
  let d := q (e.symm (x,0))
  have coord (a : E) (t : Y) (ea : e a = (x,t-s)) : q a = d + (L t - L s) := by
    rw [← map_sub,← e.symm_apply_apply a,ea,
      show (x,t-s) = (x,(0:Y)) + ((0:X),t-s) by simp,map_add,map_add]
    rfl
  have inc : Boundary.shifted (L '' T + C) (L s-d) ⊆ sliceAt (thickChart P (frameBase e) q C) x := by
    rintro _ ⟨_,⟨_,⟨t,ht,rfl⟩,b,hb,rfl⟩,rfl⟩
    obtain ⟨a,ha,ea⟩ := sub ⟨t,ht,rfl⟩
    have ex : (e a).1 = x := congrArg Prod.fst ea
    refine ⟨(a,b),⟨ha,hb⟩,Prod.ext ex ?_⟩
    change q a+b = L t+b-(L s-d)
    rw [coord a t ea]
    abel
  refine ⟨inc,fun eq => Subset.antisymm ?_ inc⟩
  rintro z ⟨⟨a,b⟩,⟨ha,hb⟩,h⟩
  change ((e a).1,q a+b) = (x,z) at h
  obtain ⟨u,eu⟩ := Prod.mk.inj h
  subst z
  have m : (e a).2 ∈ sec4 (e '' P) x := ⟨a,ha,Prod.ext u rfl⟩
  rw [eq] at m
  obtain ⟨t,ht,et⟩ := m
  refine ⟨_,⟨_,⟨t,ht,rfl⟩,b,hb,rfl⟩,?_⟩
  change L t+b-(L s-d) = q a+b
  rw [coord a t (Prod.ext u et.symm)]
  abel

theorem frame_projection (nc : C.Nonempty) :
    Prod.fst '' (thickChart P (frameBase e) q C) = Prod.fst '' (e '' P) := by
  rw [thick_base nc,image_image]
  rfl

theorem TemplateHits.fits (gen : TemplateHits (e '' P) T)
    (k : IsCompact P) (v : Convex ℝ P) (nt : T.Nonempty)
    (nc : C.Nonempty) (q : E →ₗ[ℝ] ↥(commonPlane P Q)) :
    Boundary.fits (thickChart P (frameBase e) q C) (frameFibre e q '' T + C) := by
  intro x hx
  rw [frame_projection nc] at hx
  have kc := k.image e.continuous
  obtain ⟨s,sub⟩ := gen.everywhere kc
    (v.linear_image e.toLinearEquiv.toLinearMap) nt x hx
  exact ⟨_,(thick_copy sub q C).1⟩

theorem GenericCopies.fits (gen : GenericCopies (e '' P) T)
    (k : IsCompact P) (v : Convex ℝ P) (nt : T.Nonempty)
    (nc : C.Nonempty) (q : E →ₗ[ℝ] ↥(commonPlane P Q)) :
    Boundary.fits (thickChart P (frameBase e) q C) (frameFibre e q '' T + C) := by
  exact (gen.contacts (k.image e.continuous)).1.fits k v nt nc q

theorem StrictCopy.thick_face {u : X} (copy : StrictCopy (e '' P) T u)
    (base : Body (frameBase e '' P))
    (q : E →ₗ[ℝ] ↥(commonPlane P Q)) :
    ∃ r, ∀ C : Set ↥(commonPlane P Q), C.Nonempty →
      tightFace (thickChart P (frameBase e) q C) (frameFibre e q '' T + C) u r := by
  obtain ⟨x,s,hx,peak,eq⟩ := copy
  refine ⟨frameFibre e q s - q (e.symm (x,0)),?_⟩
  intro C nc y hy support
  rw [frame_projection nc] at hy
  rw [thick_base nc] at support
  have hx' := hx
  rw [image_image] at hx'
  have le := base.le_support 0 u hx'
  rw [sub_zero,← support] at le
  have ex := peak y hy le
  subst y
  exact (thick_copy eq.ge q C).2 eq

end Matheron.Liu
