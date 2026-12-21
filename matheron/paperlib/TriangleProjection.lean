import ExtrusionGerm
import SixFrontier
import ContactSegments
import RodTransform

/-! Straighten a nonzero segment. The five-dimensional triangular test
then gives an idempotent on the original plot that kills this direction. -/
open Set Filter Module Matheron.Contact Matheron.Boundary Matheron.Fibre Matheron.Mean
open scoped Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "D" => (X × X)
local notation "R" => (D →ₗ[ℝ] D)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Coords" => (D × X)
variable {H : Set D}

local notation "Y" => EuclideanSpace ℝ (Fin 3)
local notation "T" => (Y × ℝ)
local notation "U" => ((Y × ℝ) × ℝ)
variable {a : X}

private theorem straighten (ha : a ≠ 0) : ∃ φ : D ≃L[ℝ] T, φ (0,a) = (0,1) := by
  let S := Submodule.span ℝ ({(0,a)} : Set D)
  have dim : finrank ℝ S = 1 :=
    finrank_span_singleton (show ((0,a):D) ≠ 0 from fun eq => ha (congrArg Prod.snd eq))
  have ds := S.finrank_quotient_add_finrank
  rw [dim,finrank_prod,finrank_euclideanSpace_fin] at ds
  let b : (D ⧸ S) ≃ₗ[ℝ] Y := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin]; omega)
  let p := b.toLinearMap.comp S.mkQ
  have kp (x : D) : p x = 0 ↔ x ∈ S := b.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero _)
  let t := (⟪a,a⟫:ℝ)⁻¹ • (innerSL ℝ a).toLinearMap.comp (LinearMap.snd ℝ X X)
  have ht : t (0,a) = 1 := inv_mul_cancel₀ (real_inner_self_pos.mpr ha).ne'
  have inj : Function.Injective (p.prod t) := by
    intro x y he
    rw [← sub_eq_zero,← map_sub] at he
    obtain ⟨l,h⟩ := Prod.mk.inj (show (p (x-y),t (x-y)) = ((0:Y),(0:ℝ)) from he)
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp ((kp _).mp l)
    rw [← hs,map_smul,ht,smul_eq_mul,mul_one] at h
    exact sub_eq_zero.mp (by rw [← hs,h,zero_smul])
  let e := LinearEquiv.ofInjectiveOfFinrankEq (p.prod t) inj (by simp [finrank_prod])
  exact ⟨e.toContinuousLinearEquiv,Prod.ext ((kp _).mpr (Submodule.subset_span (mem_singleton _))) ht⟩

private theorem straight_grow (H : Set D) {φ : D ≃L[ℝ] T} (hit : φ (0,a) = (0,1)) :
    φ '' (H + LinearMap.inr ℝ X X '' rod a) = grow (φ '' H) := by
  let m := φ.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ X X)
  let j := LinearMap.inr ℝ Y ℝ
  have eq : m '' rod a = j '' unitSegment := by
    have e : m a = j 1 := hit
    rw [rod,unitSegment,← segment_eq_Icc (show (-1:ℝ) ≤ 1 by norm_num),
      ← convexHull_pair,← convexHull_pair,m.image_convexHull,j.image_convexHull]
    simp only [image_insert_eq,image_singleton,map_neg,e]
  rw [image_add,image_image]
  change φ '' H + m '' rod a = _
  rw [eq]
  ext ⟨x,t⟩
  constructor
  · rintro ⟨⟨y,z⟩,h,_,⟨u,hu,rfl⟩,e⟩
    change (y+0,z+u) = (x,t) at e
    rw [add_zero] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨z,h,u,hu,rfl⟩
  rintro ⟨z,h,u,hu,e⟩
  exact ⟨(x,z),h,_,⟨u,hu,rfl⟩,Prod.ext (add_zero _) e⟩

/-- Descend through the auxiliary coordinate on which the projector vanishes. -/
private theorem descend {A : Set T} (s : Source A)
    (test : ∀ f t, det A f t = 0) :
    ∃ r : T →ₗ[ℝ] T, (∀ x, r (r x) = r x) ∧ r (0,1) = 0 ∧
      Mix r A ∧ ∃ c, A = mirror r '' A + {c} := by
  have h := match_of_det s.compact s.convex triangle_body.compact triangle_body.convex test
  obtain ⟨m,id,zero,mix,c,eq⟩ := remove_triangle s (triangular s h (by
    rw [finrank_euclideanSpace_fin]; exact allDirect_five))
  let j : T →ₗ[ℝ] U := left ℝ
  let d : U →ₗ[ℝ] T :=
    ((LinearMap.fst ℝ Y ℝ).comp (LinearMap.fst ℝ (Y × ℝ) ℝ)).prod (LinearMap.snd ℝ (Y × ℝ) ℝ)
  let r := d.comp (m.comp j)
  have dj (y) : d (j y) = y := rfl
  have pd (x : U) : r (d x) = d (m x) := by
    have e : j (d x) - x = ((0,-x.1.2),0) := by
      change ((x.1.1,0),x.2) - x = _
      ext <;> simp
    have kill := congrArg m e
    rw [map_sub,zero,sub_eq_zero] at kill
    exact congrArg d kill
  have im : d '' (j '' A) = A := by rw [image_image]; exact image_id _
  refine ⟨r,?_,?_,?_,d c,?_⟩
  · intro y
    change r (d (m (j y))) = d (m (j y))
    rw [pd,id]
  · change d (m ((0,0),1)) = 0
    rw [zero,map_zero]
  · intro x hx y hy
    have mem := mem_image_of_mem d (mix _ (mem_image_of_mem j hx) _ (mem_image_of_mem j hy))
    rw [show left ℝ '' A = j '' A from rfl,im,map_add,dj,← map_sub j] at mem
    exact mem
  have tr := congrArg (fun S => d '' S) eq
  change d '' (j '' A) = d '' (mirror m '' (j '' A) + {c}) at tr
  rw [im,image_add,image_singleton,image_image,image_image] at tr
  have f : (fun x => d (mirror m (j x))) = ⇑(mirror r) := by
    funext x
    rw [mirror_apply,map_sub,map_sub,dj]
    rfl
  rwa [f] at tr

theorem RealCross.projector (k : IsCompact H) (v : Convex ℝ H)
    (full : (interior H).Nonempty) (no : ¬ HasCentre H) (na : a ≠ 0)
    (h : RealCross H (H + LinearMap.inr ℝ X X '' rod a)) :
    ∃ r : R, (∀ z, r (r z) = r z) ∧ r (0,a) = 0 ∧
      Mix r H ∧ ∃ c, H = mirror r '' H + {c} := by
  obtain ⟨φ,hit⟩ := straighten na
  have l := k.add ((Boundary.Endpoint.rod_compact a).image (LinearMap.inr ℝ X X).continuous_of_finiteDimensional)
  have s : Source (φ '' H) := by
    refine ⟨k.image φ.continuous,v.linear_image φ.toLinearEquiv.toLinearMap,?_,?_⟩
    · have inside : (interior (φ '' H)).Nonempty := by
        change (interior (φ.toHomeomorph '' H)).Nonempty
        rw [← φ.toHomeomorph.image_interior]
        exact full.image _
      exact (inside.image Prod.fst).mono (isOpenMap_fst.image_interior_subset (φ '' H))
    intro hc
    have bad := centre_of_map (f := φ.symm.toLinearEquiv.toLinearMap) hc
    change HasCentre (φ.symm '' (φ '' H)) at bad
    exact no (by simpa using bad)
  obtain ⟨m,id,zero,mix,d,eq⟩ := descend s (h.extrusion k l φ (straight_grow H hit))
  let r := φ.symm.toLinearEquiv.toLinearMap.comp (m.comp φ.toLinearEquiv.toLinearMap)
  have act (x) : r x = φ.symm (m (φ x)) := rfl
  refine ⟨r,fun x => ?_,?_,?_,φ.symm d,?_⟩
  · simp only [act,φ.apply_symm_apply,id]
  · rw [act,hit,zero,map_zero]
  · intro x hx y hy
    have e := mem_image_of_mem φ.symm (mix _ (mem_image_of_mem φ hx) _ (mem_image_of_mem φ hy))
    simpa only [map_add,φ.symm_apply_apply,φ.symm_image_image,← map_sub φ,act] using e
  have tr := congrArg (fun S => φ.symm '' S) eq
  change φ.symm '' (φ '' H) = φ.symm '' (mirror m '' (φ '' H) + {d}) at tr
  rw [φ.symm_image_image,image_add,image_singleton,image_image,image_image] at tr
  have f : (fun x => φ.symm (mirror m (φ x))) = ⇑(mirror r) := by
    funext x
    rw [mirror_apply,map_sub,map_sub,φ.symm_apply_apply]
    rfl
  rwa [f] at tr

end Matheron.DoubleTilt
