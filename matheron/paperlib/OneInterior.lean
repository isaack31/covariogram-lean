import ModelLines

/-! A pair of transverse segments cannot occur at a minimum and a
single tracked contact. Only the minimum side needs opposite faces. -/
open Set MeasureTheory Module Matheron.Contact Matheron.Liu
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "E" => EuclideanSpace ℝ (Fin 6)
section Thin
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    {U : Set Y}

private theorem full_span (v : Convex ℝ U) (o : 0 ∈ U) :
    (interior U).Nonempty ↔ Submodule.span ℝ U = ⊤ := by
  have n : (affineSpan ℝ U : Set Y).Nonempty := ⟨0,subset_affineSpan ℝ U o⟩
  rw [v.interior_nonempty_iff_affineSpan_eq_top,
    ← AffineSubspace.direction_eq_top_iff_of_nonempty n,direction_affineSpan]
  have same : vectorSpan ℝ U = Submodule.span ℝ U := by
    refine le_antisymm ?_ (Submodule.span_le.mpr fun x hx => ?_)
    · rw [vectorSpan_def]
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)
    simpa using vsub_mem_vectorSpan ℝ hx o
  rw [same]

theorem thin_sweep (dim : finrank ℝ Y = 2)
    (k : IsCompact U) (v : Convex ℝ U) (o : 0 ∈ U) (s : -U = U)
    (small : ¬ (interior U).Nonempty) (two : U.Nontrivial) :
    ∃ a : Y, a ≠ 0 ∧ U = sweep {-a} (a+a) 1 := by
  obtain ⟨a,ha,top⟩ := k.exists_isMaxOn ⟨0,o⟩ continuous_norm.continuousOn
  have na : a ≠ 0 := by
    rintro rfl
    have z (x) (hx : x ∈ U) : x = 0 := norm_le_zero_iff.mp (by simpa using top hx)
    exact two.not_subsingleton fun x hx y hy => (z x hx).trans (z y hy).symm
  have low := Submodule.finrank_lt_finrank_of_lt
    (lt_top_iff_ne_top.mpr (mt (full_span v o).mpr small))
  rw [finrank_top,dim] at low
  have line : ℝ ∙ a = Submodule.span ℝ U := Submodule.eq_of_le_of_finrank_le
    (Submodule.span_mono (singleton_subset_iff.mpr ha)) (by rw [finrank_span_singleton na]; omega)
  refine ⟨a,na,Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp
      (show x ∈ ℝ ∙ a by rw [line]; exact Submodule.subset_span hx)
    have h : ‖r • a‖ ≤ ‖a‖ := top hx
    rw [norm_smul,Real.norm_eq_abs] at h
    have l := abs_le.mp ((mul_le_mul_iff_left₀ (norm_pos_iff.mpr na)).mp
      (h.trans_eq (one_mul ‖a‖).symm))
    refine ⟨(r+1)/2,⟨by linarith [l.1],by linarith [l.2]⟩,mem_singleton_iff.mpr ?_⟩
    module
  rintro x ⟨r,hr,hx⟩
  have m : -a ∈ U := by rw [← s]; exact neg_mem_neg.mpr ha
  have eq : x = (1-r) • (-a) + r • a := by
    rw [← sub_add_cancel x (r • (a+a)),mem_singleton_iff.mp hx]
    module
  rw [eq]
  exact v m ha (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)

end Thin

variable {W : Submodule ℝ E} {U T : Set ↥W}
variable {K P Q : Set E} {σ : E →ₗ[ℝ] W}

/-- The moving section need only be located. The fixed section is
the minimum template, with two opposite realisations. -/
theorem LinesAtContacts.one_interior (lines : LinesAtContacts K P Q)
    (hK : Body K) (sum : K = P+Q) (kp : IsCompact P) (vp : Convex ℝ P)
    (dq : finrank ℝ (directions Q) = 4) (same : W = commonPlane P Q)
    (dim : finrank ℝ W = 2) (ret : ∀ z : W, σ z = z)
    {i j : BaseContact K} (moving : LocatedAt P Q i U) (model : ModelAt Q P j σ T)
    (ku : IsCompact U) (vu : Convex ℝ U) (ou : 0 ∈ U) (su : -U = U)
    (kt : IsCompact T) (vt : Convex ℝ T) (ot : 0 ∈ T) (body : Body (T+U)) :
    (interior T).Nonempty ∨ (interior U).Nonempty := by
  by_contra neither
  have h := not_or.mp neither
  have two {A : Set ↥W} (o : 0 ∈ A) (nz : A ≠ 0) : A.Nontrivial := by
    by_contra sub
    apply nz
    ext x
    exact ⟨fun hx => (not_nontrivial_iff.mp sub) hx o,fun hx => (show x = 0 from hx).symm ▸ o⟩
  have tu := two ou (fun e => h.1 (by simpa only [e,add_zero] using body.full))
  have tt := two ot (fun e => h.2 (by simpa only [e,zero_add] using body.full))
  obtain ⟨a,_,seg⟩ := thin_sweep dim ku vu ou su h.2 tu
  subst W
  obtain ⟨p,hp,q,hq,eq,v,hv⟩ := moving.location
  have ker : LinearMap.ker (frameBase j.frame) = directions Q :=
    SetLike.ext fun z => model.kernel z
  have force := lines i moving.kernel p hp q hq eq.symm (frameBase j.frame) σ ker ret
  have run := LineCancellations.no_crossing hK sum kp vp dq dim ker ret force
  let b := -a-v
  have shape : shifted U v = sweep {b} (a+a) 1 := by
    rw [seg]
    ext x
    constructor
    · rintro ⟨y,⟨r,hr,hy⟩,rfl⟩
      exact ⟨r,hr,mem_singleton_iff.mpr (by rw [sub_right_comm,mem_singleton_iff.mp hy])⟩
    rintro ⟨r,hr,hx⟩
    refine ⟨x+v,⟨r,hr,mem_singleton_iff.mpr ?_⟩,add_sub_cancel_right _ _⟩
    rw [add_sub_right_comm,mem_singleton_iff.mp hx]
    exact sub_add_cancel _ _
  have shift : sweep T (a+a) 1 = shifted (T+U) (-a) := by
    rw [seg]
    ext x
    constructor
    · rintro ⟨r,hr,hx⟩
      refine ⟨(x-r • (a+a))+(-a+r • (a+a)),⟨_,hx,_,⟨r,hr,?_⟩,rfl⟩,?_⟩
      · exact mem_singleton_iff.mpr (add_sub_cancel_right _ _)
      change x-r • (a+a)+(-a+r • (a+a))- -a = x
      abel
    rintro ⟨_,⟨t,ht,u,⟨r,hr,hu⟩,rfl⟩,rfl⟩
    refine ⟨r,hr,?_⟩
    change t+u- -a-r • (a+a) ∈ T
    rw [sub_right_comm,add_sub_assoc,mem_singleton_iff.mp hu,add_sub_cancel_right]
    exact ht
  have pos : 0 < volume.real (sweep T (a+a) 1) := by
    rw [shift,shifted_volume]
    exact vol_pos body
  obtain ⟨all,l,d,plus,minus⟩ := model.faces {b} (singleton_nonempty _)
  have offset (r : commonPlane P Q) : shifted T (r-b) = shifted (T+{b}) r := by
    rw [shifted,shifted,add_singleton,image_image]
    simp only [show ∀ x : commonPlane P Q, x-(r-b) = x+b-r by intro x; abel]
  have axis : a+a ∈ Submodule.span ℝ T := by
    refine run j.dir {b} T (a+a) (l-b) (d-b) (hv.trans shape)
      isCompact_singleton (convex_singleton _) (singleton_nonempty _) kt vt ot tt pos ?_ ?_ ?_
    · intro x hx
      obtain ⟨r,hr⟩ := all x hx
      exact ⟨r-b,by rw [offset]; exact hr⟩
    · intro x hx ex
      rw [offset]
      exact plus x hx ex
    intro x hx ex
    rw [offset]
    exact minus x hx ex
  have along : a ∈ Submodule.span ℝ T := by
    have mem := Submodule.smul_mem (Submodule.span ℝ T) (1/2:ℝ) axis
    rwa [show (1/2:ℝ) • (a+a) = a by module] at mem
  apply h.1
  apply (full_span vt ot).mpr
  apply top_unique
  have o : 0 ∈ T+U := ⟨0,ot,0,ou,add_zero _⟩
  rw [← (full_span body.convex o).mp body.full]
  apply Submodule.span_le.mpr
  rw [seg]
  rintro _ ⟨t,ht,u,⟨r,_,hu⟩,rfl⟩
  apply Submodule.add_mem _ (Submodule.subset_span ht)
  rw [← sub_add_cancel u (r • (a+a)),mem_singleton_iff.mp hu]
  exact Submodule.add_mem _ (Submodule.neg_mem _ along) (Submodule.smul_mem _ r axis)

end Matheron.Boundary
