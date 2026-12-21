import ContactMinima

/-! No opposite normal is needed to test the area of two minimum
sections. In particular at least one summand has no singleton support
face in any direction coming from the quotient by the other. -/
open Set MeasureTheory Module Matheron.Contact Matheron.Liu
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Frame" => (E ≃L[ℝ] (X × Y))
variable {K P Q : Set E} {W : Submodule ℝ E} {σ : E →ₗ[ℝ] W}
  {e e' : Frame} {R S : Set Y} {u v : X}

theorem ContactAreas.one_sided (areas : ContactAreas K P Q) (hK : Body K) (sum : K = P+Q)
    (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (same : W = commonPlane P Q) (ret : ∀ z : W, σ z = z)
    (pa : ∀ z, (e z).1 = 0 ↔ z ∈ directions P)
    (pb : ∀ z, (e' z).1 = 0 ↔ z ∈ directions Q)
    (nr : R.Nonempty) (ns : S.Nonempty)
    (hr : TemplateHits (e '' Q) R) (hs : TemplateHits (e' '' P) S)
    (cr : StrictCopy (e '' Q) R u) (cs : StrictCopy (e' '' P) S v) :
    Body (frameFibre e σ '' R + frameFibre e' σ '' S) := by
  obtain ⟨a,_,_,ma⟩ := contact_at_minimum hK sum (same.trans (inf_comm _ _)) ret pa nr hr cr
  obtain ⟨b,_,_,mb⟩ := contact_at_minimum hK (sum.trans (add_comm _ _)) same ret pb ns hs cs
  exact areas.full_models same kp vp kq vq ma mb

/-- A normal of the quotient by P exposes just one point of Q,
not merely a unique point in its two-dimensional projection. -/
def PointSupport (Q P : Set E) : Prop :=
  ∃ (e : Frame) (u : X) (y : E), (∀ z, (e z).1 = 0 ↔ z ∈ directions P) ∧
    y ∈ Q ∧ ∀ z ∈ Q, ⟪u,(e y).1⟫ ≤ ⟪u,(e z).1⟫ → z = y

private theorem point_model (kq : IsCompact Q) {y : E} (hy : y ∈ Q)
    (unique : ∀ z ∈ Q, ⟪u,(e y).1⟫ ≤ ⟪u,(e z).1⟫ → z = y) :
    TemplateHits (e '' Q) {0} ∧ StrictCopy (e '' Q) {0} u := by
  constructor
  · intro w
    apply subset_closure
    obtain ⟨z,hz,max⟩ := kq.exists_isMaxOn ⟨y,hy⟩
      (show Continuous (fun z => ⟪w,(e z).1⟫) by fun_prop).continuousOn
    refine ⟨(e z).1,?_, -((e z).2),?_⟩
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact max hx
    rintro _ ⟨_,hp,rfl⟩
    simp only [mem_singleton_iff.mp hp,zero_sub,neg_neg]
    exact ⟨z,hz,rfl⟩
  refine ⟨(e y).1,-((e y).2),⟨_,⟨y,hy,rfl⟩,rfl⟩,?_,?_⟩
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩ le
    rw [unique z hz le]
  ext w
  rw [image_singleton,zero_sub,neg_neg,mem_singleton_iff]
  constructor
  · rintro ⟨z,hz,eq⟩
    have low : ⟪u,(e y).1⟫ ≤ ⟪u,(e z).1⟫ := by rw [eq]
    rw [unique z hz low] at eq
    exact (congrArg Prod.snd eq).symm
  rintro rfl
  exact ⟨y,hy,rfl⟩

theorem ContactAreas.no_point_pair (areas : ContactAreas K P Q) (hK : Body K)
    (sum : K = P+Q) (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dim : finrank ℝ (commonPlane P Q) = 2) :
    ¬ (PointSupport Q P ∧ PointSupport P Q) := by
  rintro ⟨⟨e,u,y,pa,hy,cy⟩,⟨e',v,x,pb,hx,cx⟩⟩
  obtain ⟨hr,cr⟩ := point_model kq hy cy
  obtain ⟨hs,cs⟩ := point_model kp hx cx
  let W := commonPlane P Q
  obtain ⟨N,hN⟩ := W.exists_isCompl
  have ret : ∀ z : W, W.projectionOnto N hN z = z := by
    intro z
    rw [Submodule.projectionOnto_apply_left]
  have h := (areas.one_sided hK sum kp vp kq vq rfl ret pa pb
    (singleton_nonempty _) (singleton_nonempty _) hr hs cr cs).full
  let _ : Nontrivial ↥W := Module.nontrivial_of_finrank_pos
    (by rw [show finrank ℝ W = 2 from dim]; norm_num : 0 < finrank ℝ W)
  simp only [image_singleton,map_zero,singleton_add_singleton,add_zero] at h
  obtain ⟨z,hz⟩ := h
  exact (infinite_of_mem_nhds z (mem_interior_iff_mem_nhds.mp hz)) (finite_singleton _)

end Matheron.Boundary
