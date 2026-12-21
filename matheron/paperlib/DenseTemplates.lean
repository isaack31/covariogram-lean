import CopyShell
import MinimumContacts
import Mathlib.Analysis.LocallyConvex.Separation

/-! Recover the minimum-volume condition from contacts in a dense
set of normal directions. A separate uncountable set of projective
slopes is used for analytic continuation. -/
open Set MeasureTheory Matheron.Contact
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Liu

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

private theorem dense_hits {C D : Set X} (k : IsCompact C) (v : Convex ℝ C)
    (hit : Dense {a : X | ∃ x ∈ C, ∀ y ∈ D, ⟪a,y⟫ ≤ ⟪a,x⟫}) : D ⊆ C := by
  intro y hy
  by_contra no
  obtain ⟨f,t,lt,gt⟩ := geometric_hahn_banach_closed_point v k.isClosed no
  let a := (InnerProductSpace.toDual ℝ X).symm f
  let : CompactSpace C := isCompact_iff_compactSpace.mp k
  let U := {p : X × C | ⟪p.1,y⟫ ≤ ⟪p.1,(p.2:X)⟫}
  have cl : IsClosed U := isClosed_le (continuous_fst.inner continuous_const)
    (continuous_fst.inner (continuous_subtype_val.comp continuous_snd))
  have mem : a ∈ Prod.fst '' U := by
    refine closure_minimal ?_ (isClosedMap_fst_of_compactSpace _ cl) (hit a)
    rintro b ⟨x,hx,maxi⟩
    exact ⟨(b,⟨x,hx⟩),maxi y hy,rfl⟩
  obtain ⟨⟨b,x⟩,hx,he⟩ := mem
  change b = a at he
  subst b
  change ⟪a,y⟫ ≤ ⟪a,(x:X)⟫ at hx
  simp only [a,InnerProductSpace.toDual_symm_apply] at hx
  exact ((lt _ x.property).trans gt).not_ge hx

def TemplateHits (J : Set (X × Y)) (T : Set Y) : Prop :=
  Dense {a : X | ∃ x : X, (∀ y ∈ Prod.fst '' J, ⟪a,y⟫ ≤ ⟪a,x⟫) ∧
    ∃ s : Y, (fun t => t - s) '' T ⊆ sec4 J x}

theorem TemplateHits.everywhere {J : Set (X × Y)} {T : Set Y} (hit : TemplateHits J T)
    (k : IsCompact J) (v : Convex ℝ J) (ne : T.Nonempty) :
    ∀ x ∈ Prod.fst '' J, ∃ s : Y, (fun t => t - s) '' T ⊆ sec4 J x := by
  let G := copyGraph J T
  have kg := copyGraph_compact k ne
  have vg : Convex ℝ G := by
    intro p hp q hq a b ha hb ab t ht
    have m := v (hp t ht) (hq t ht) ha hb ab
    change (a • p.1 + b • q.1,a • (t-p.2) + b • (t-q.2)) ∈ J at m
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,ab,one_smul] at m
    exact m
  have sub : Prod.fst '' J ⊆ Prod.fst '' G := by
    apply dense_hits (kg.image continuous_fst) (vg.linear_image (LinearMap.fst ℝ X Y))
    unfold TemplateHits at hit
    apply hit.mono
    rintro a ⟨x,maxi,s,inc⟩
    exact ⟨x,⟨(x,s),fun t ht => inc ⟨t,ht,rfl⟩,rfl⟩,maxi⟩
  intro x hx
  obtain ⟨⟨u,s⟩,hs,rfl⟩ := sub hx
  refine ⟨s,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact hs t ht

theorem sec4_vertical {A B : Set (X × Y)} {c : X}
    (vert : ∀ b ∈ B, b.1 = c) (x : X) :
    sec4 (A+B) (x+c) = sec4 A x + Prod.snd '' B := by
  ext w
  constructor
  · rintro ⟨⟨a,u⟩,ha,⟨b,v⟩,hb,h⟩
    have e : b = c := vert _ hb
    subst b
    change (a+c,u+v) = (x+c,w) at h
    have ax := add_right_cancel (Prod.mk.inj h).1
    subst a
    exact ⟨u,ha,v,⟨(c,v),hb,rfl⟩,(Prod.mk.inj h).2⟩
  · rintro ⟨u,hu,_,⟨⟨b,v⟩,hb,rfl⟩,rfl⟩
    have e : b = c := vert _ hb
    subst b
    exact ⟨(x,u),hu,(c,v),hb,rfl⟩

theorem sec4_vertical_copy {A B : Set (X × Y)} {c x : X} {U : Set Y} {s : Y}
    (vert : ∀ b ∈ B, b.1 = c) (copy : sec4 A x = (fun t => t-s) '' U) :
    sec4 (A+B) (x+c) = (fun t => t-s) '' (U + Prod.snd '' B) := by
  rw [sec4_vertical vert,copy]
  ext w
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,v,hv,rfl⟩
    exact ⟨u+v,⟨u,hu,v,hv,rfl⟩,by change u+v-s = u-s+v; abel⟩
  · rintro ⟨_,⟨u,hu,v,hv,rfl⟩,rfl⟩
    exact ⟨u-s,⟨u,hu,rfl⟩,v,hv,by change u-s+v = u+v-s; abel⟩

theorem TemplateHits.minimum {J : Set (X × Y)} {T : Set Y} (hit : TemplateHits J T)
    (k : IsCompact J) (v : Convex ℝ J) (ne : T.Nonempty)
    {x : X} {s : Y} (copy : sec4 J x = (fun t => t-s) '' T) :
    ∀ y ∈ Prod.fst '' J, volume.real (sec4 J x) ≤ volume.real (sec4 J y) := by
  intro y hy
  obtain ⟨r,sub⟩ := hit.everywhere k v ne y hy
  have tr (z : Y) : volume.real ((fun t => t-z) '' T) = volume.real T := by
    have e : (fun t => t-z) '' T = (-z) +ᵥ T := by
      simp only [sub_eq_add_neg,add_comm _ (-z)]
      rfl
    rw [e,measureReal_def,measure_vadd]
    rfl
  rw [copy,tr,← tr r]
  exact measureReal_mono sub (sec4_compact k y).measure_lt_top.ne

end Matheron.Liu
