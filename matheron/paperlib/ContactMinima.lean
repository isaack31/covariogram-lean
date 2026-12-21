import CommonCurve
import PairedArea
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Recover the interior needed by the two-minimum sign test from
positive area at two contacts. Neither opposite is required here. -/
open Set MeasureTheory Module Matheron.Liu
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "E" => EuclideanSpace ℝ (Fin 6)
variable {K P Q : Set E} {W : Submodule ℝ E}
    {a b : BaseContact K} {U T : Set ↥W}

/-- Every pair of contacts with the defining volume limits is tested
in the actual plane of overlap. -/
def ContactAreas (K P Q : Set E) : Prop :=
  ∀ (W : Submodule ℝ E), W = commonPlane P Q →
    ∀ a b : BaseContact K,
    (∀ z, (a.frame z).1 = 0 ↔ z ∈ directions P) →
    (∀ z, (b.frame z).1 = 0 ↔ z ∈ directions Q) →
    ∀ x ∈ P, ∀ y ∈ Q, a.x = (a.frame (x+y)).1 → b.x = (b.frame (x+y)).1 →
    0 < volume.real (sectionAt P W x + sectionAt Q W y)

theorem full_of_positive {D : Set ↥W} (v : Convex ℝ D)
    (h : 0 < volume.real D) : (interior D).Nonempty := by
  rw [v.interior_nonempty_iff_affineSpan_eq_top]
  by_contra miss
  have z : volume D = 0 := measure_mono_null (subset_affineSpan ℝ D)
    (Measure.addHaar_affineSubspace volume _ miss)
  simp [measureReal_def,z] at h

private theorem translated_sum (r s : W) :
    {r+s}+(shifted T s + shifted U r) = U+T := by
  ext z
  constructor
  · rintro ⟨_,hu,_,⟨_,⟨v,hv,rfl⟩,_,⟨w,hw,rfl⟩,rfl⟩,rfl⟩
    rw [mem_singleton_iff.mp hu]
    exact ⟨w,hw,v,hv,show w+v = r+s+(v-s+(w-r)) by abel⟩
  · rintro ⟨w,hw,v,hv,rfl⟩
    exact ⟨r+s,rfl,_,⟨_,⟨v,hv,rfl⟩,_,⟨w,hw,rfl⟩,rfl⟩,
      show r+s+(v-s+(w-r)) = w+v by abel⟩

private theorem restore {D : Set ↥W} (v : Convex ℝ D) (k : IsCompact D)
    (h : 0 < volume.real D) (m : W) : Body ({m}+D) := by
  refine ⟨(convex_singleton _).add v,isCompact_singleton.add k,?_⟩
  rw [show {m}+D = (Homeomorph.addLeft m) '' D by rw [singleton_add]; rfl,
    ← Homeomorph.image_interior]
  exact (full_of_positive v h).image _

private theorem replace_location (ma : LocatedAt P Q a U)
    {p x y : E} (hp : p ∈ P) (hx : x ∈ P) (eq : a.x = (a.frame (p+y)).1) :
    a.x = (a.frame (x+y)).1 := by
  have d := (ma.kernel (p-x)).mpr (Submodule.subset_span ⟨p,hp,x,hx,rfl⟩)
  rw [map_sub,Prod.fst_sub,sub_eq_zero] at d
  rw [eq,map_add,map_add,Prod.fst_add,Prod.fst_add,d]

theorem ContactAreas.full_models (areas : ContactAreas K P Q) (same : W = commonPlane P Q)
    (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (ma : LocatedAt P Q a U) (mb : LocatedAt Q P b T) :
    Body (U+T) := by
  obtain ⟨p,hp,y,hy,eq,r,er⟩ := ma.location
  obtain ⟨q,hq,x,hx,eq',s,es⟩ := mb.location
  have ea := replace_location ma hp hx eq
  have eb := replace_location mb hq hy eq'
  rw [add_comm y x] at eb
  have tr := translated_sum (U := U) (T := T) r s
  rw [← es,← er] at tr
  have pos : 0 < volume.real (sectionAt P W x + sectionAt Q W y) := by
    exact areas W same a b ma.kernel mb.kernel x hx y hy ea eb
  rw [← tr]
  exact restore (W := W) (D := sectionAt P W x + sectionAt Q W y)
    ((section_convex vp W x).add (section_convex vq W y))
    ((section_compact kp W x).add (section_compact kq W y)) pos (r+s)

end Matheron.Boundary
