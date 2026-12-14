import LowDimension

open MeasureTheory Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron

variable {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}
local notation "V" => EuclideanSpace ℝ (Fin n)

/-- The two widths and all four contacts occur simultaneously. -/
theorem Ambiguous.support_rectangle (hn : 2 ≤ n) (amb : Ambiguous K) :
    ∃ u v, SupportRectangle K (inradius K) u v := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hK,L,hL,eq,bad⟩ := amb
  exact rectangle_of_bridge hK hL (Surface.analyticBridge hn hK hL) eq bad

theorem Ambiguous.contacts (hn : 2 ≤ n) (amb : Ambiguous K) :
    ∃ u v : V, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u ≠ v ∧ u ≠ -v ∧
      Contact K 0 u v ∧ Contact K 0 u (-v) ∧ Contact K 0 (-u) v ∧ Contact K 0 (-u) (-v) := by
  obtain ⟨u,v,s⟩ := amb.support_rectangle hn
  exact ⟨u,v,s.unit_u,s.unit_v,s.ne,s.ne_neg,s.pp,s.pm,s.mp,s.mm⟩

def supportFace (K : Set V) (u : V) : Set V := {x ∈ K | ⟪u,x⟫ = supportValue K 0 u}

def SymmetricFace (K : Set V) (u : V) : Prop :=
  ∃ p : V, ∀ x ∈ supportFace K u, p + p - x ∈ supportFace K u

private theorem face_middle (hK : Body K) {u v p : V} (pp : Contact K 0 u v)
    (pm : Contact K 0 u (-v)) (sym : ∀ x ∈ supportFace K u, p + p - x ∈ supportFace K u) :
    midSupport K v = ⟪v,p⟫ := by
  obtain ⟨x,hx,a,b⟩ := pp
  obtain ⟨y,hy,c,d⟩ := pm
  rw [sub_zero] at a b c d
  have lo := hK.le_support 0 (-v) (sym x ⟨hx,a⟩).1
  have hi := hK.le_support 0 v (sym y ⟨hy,c⟩).1
  simp only [sub_zero,inner_neg_left,inner_sub_right,inner_add_right] at lo hi d
  unfold midSupport
  linarith

/-- At least one pair of opposite support faces must both lack a centre of symmetry. -/
theorem Ambiguous.asymmetric_faces (hn : 2 ≤ n) (amb : Ambiguous K) :
    ∃ u : V, ‖u‖ = 1 ∧ ¬ SymmetricFace K u ∧ ¬ SymmetricFace K (-u) := by
  obtain ⟨A,B,h⟩ := amb.crossContacts hn
  have asym (u : V) (hu : u ∈ A) : ¬ SymmetricFace K u := by
    rintro ⟨p,hp⟩
    obtain ⟨v,hv,bad⟩ := (h.miss p).2
    exact bad (face_middle amb.1 (h.meet u hu v hv) (h.meet u hu _ (h.right v hv).2) hp)
  obtain ⟨u,hu,_⟩ := (h.miss 0).1
  exact ⟨u,(h.left u hu).1,asym _ hu,asym _ (h.left u hu).2⟩

theorem uniqueness_of_symmetric_faces (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L)
    (sym : ∀ u : V, ‖u‖ = 1 → SymmetricFace K u ∨ SymmetricFace K (-u)) :
    Equivalent K L := by
  by_contra bad
  obtain ⟨u,hu,a,b⟩ := Ambiguous.asymmetric_faces hn ⟨hK,L,hL,eq,bad⟩
  exact (sym u hu).elim a b

private theorem face_width (hK : Body K) {u v : V} (hv : ‖v‖ = 1)
    (pp : Contact K 0 u v) (pm : Contact K 0 u (-v)) :
    supportValue K 0 v + supportValue K 0 (-v) ≤ diam (supportFace K u) := by
  obtain ⟨x,hx,a,b⟩ := pp
  obtain ⟨y,hy,c,d⟩ := pm
  rw [sub_zero] at a b c d
  rw [inner_neg_left] at d
  have e := real_inner_le_norm v (x-y)
  rw [inner_sub_right,hv,one_mul] at e
  have f := dist_le_diam_of_mem (s := supportFace K u)
    (hK.compact.isBounded.subset fun _ h => h.1) (show x ∈ supportFace K u from ⟨hx,a⟩)
    (show y ∈ supportFace K u from ⟨hy,c⟩)
  rw [dist_eq_norm] at f
  linarith

theorem uniqueness_of_small_faces (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L)
    (small : ∀ u : V, ‖u‖ = 1 → diam (supportFace K u) ≤ 2 * inradius K) :
    Equivalent K L := by
  by_contra bad
  obtain ⟨u,v,s⟩ := Ambiguous.support_rectangle hn ⟨hK,L,hL,eq,bad⟩
  exact s.width_v.not_ge ((face_width hK s.unit_v s.pp s.pm).trans (small u s.unit_u))

private theorem inside_below (hK : Body K) {u x : V} (hu : ‖u‖ = 1) (hx : x ∈ interior K) :
    ⟪u,x⟫ < supportValue K 0 u := by
  obtain ⟨_,_,p,_,_,lower⟩ := Caps.centre_bounds hK hx
  exact sub_pos.mp (p.trans_le (lower u hu).1)

/-- A body with at most one unit supporting normal at every boundary
point is determined by its covariogram. -/
theorem uniqueness_of_unique_normal (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L)
    (reg : ∀ x ∈ frontier K, ∀ u v : V, ‖u‖ = 1 → ‖v‖ = 1 →
      ⟪u,x⟫ = supportValue K 0 u → ⟪v,x⟫ = supportValue K 0 v → u = v) :
    Equivalent K L := by
  by_contra bad
  have amb : Ambiguous K := ⟨hK,L,hL,eq,bad⟩
  obtain ⟨u,v,hu,hv,ne,_,⟨x,hx,a,b⟩,_⟩ := amb.contacts hn
  rw [sub_zero] at a b
  exact ne (reg x ⟨subset_closure hx,fun hi => (inside_below hK hu hi).ne a⟩ u v hu hv a b)

/-- A strictly convex body is determined by its covariogram in every
dimension at least two, with no regularity or diameter restriction. -/
theorem uniqueness_of_strictConvex (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (sc : StrictConvex ℝ K) : Equivalent K L := by
  apply uniqueness_of_symmetric_faces hn hK hL eq
  intro u hu
  obtain ⟨x,hx,a,_⟩ := hK.max_support 0 u
  rw [sub_zero] at a
  refine Or.inl ⟨x, ?_⟩
  rintro y ⟨hy,c⟩
  have xy : x = y := by
    refine sc.eq hx hy (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num) ?_
    intro hi
    have e := inside_below hK hu hi
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,c,← a] at e
    linarith
  rw [← xy,add_sub_cancel_right]
  exact ⟨hx,a.symm⟩

/-- The two support coordinates of an ambiguous body fill a nondegenerate
rectangle. No orthogonality of u and v is assumed. -/
theorem Ambiguous.rectangle (hn : 2 ≤ n) (amb : Ambiguous K) :
    ∃ (u v : V) (a b c d : ℝ), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u ≠ v ∧ u ≠ -v ∧ a < b ∧ c < d ∧
      (fun x => (⟪u,x⟫,⟪v,x⟫)) '' K = Icc a b ×ˢ Icc c d := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨u,v,hu,hv,ne,opp,wu,wv,pp,pm,mp,mm⟩ := amb.support_rectangle hn
  have hK := amb.1
  have pos := hK.inball.1
  have up : -supportValue K 0 (-u) < supportValue K 0 u := by linarith
  have vp : -supportValue K 0 (-v) < supportValue K 0 v := by linarith
  let f := (innerSL ℝ u).toLinearMap.prod (innerSL ℝ v).toLinearMap
  refine ⟨u,v,_,_,_,_,hu,hv,ne,opp,up,vp,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have mem (w : V) : ⟪w,x⟫ ∈ Icc (-supportValue K 0 (-w)) (supportValue K 0 w) := by
      have l := hK.le_support 0 (-w) hx
      rw [sub_zero,inner_neg_left] at l
      exact ⟨neg_le.mp l,by simpa using hK.le_support 0 w hx⟩
    exact ⟨mem u,mem v⟩
  rw [← segment_eq_Icc up.le,← segment_eq_Icc vp.le,← convexHull_pair,← convexHull_pair,
    ← convexHull_prod]
  refine convexHull_min ?_ (hK.convex.linear_image f)
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  simp only [mem_insert_iff,mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · obtain ⟨x,hx,s,t⟩ := mm
    exact ⟨x,hx,Prod.ext (by simpa using congrArg Neg.neg s) (by simpa using congrArg Neg.neg t)⟩
  · obtain ⟨x,hx,s,t⟩ := mp
    exact ⟨x,hx,Prod.ext (by simpa using congrArg Neg.neg s) (by simpa using t)⟩
  · obtain ⟨x,hx,s,t⟩ := pm
    exact ⟨x,hx,Prod.ext (by simpa using s) (by simpa using congrArg Neg.neg t)⟩
  · obtain ⟨x,hx,s,t⟩ := pp
    exact ⟨x,hx,Prod.ext (by simpa using s) (by simpa using t)⟩

end Matheron
