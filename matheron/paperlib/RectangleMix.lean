import PhysicalRectangles
import SquareShapes

/-! A mixing projection of a parallelogram must preserve each of its
two edge directions. This determines one common frame for summands. -/
open Set Filter Matheron.Contact Matheron.Boundary Matheron.Fibre Matheron.FourRays
open scoped Pointwise Topology
noncomputable section
namespace Matheron.DoubleTilt.Rectangles
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Frame" => (X ≃L[ℝ] (ℝ × ℝ))
variable {I J : Set (X × X)} {F : Family I} {G : Family J}
    {A B : Set X} {a b : ℝ} {e : Frame} {r : X →ₗ[ℝ] X}

private def cut (e : Frame) : X →ₗ[ℝ] X :=
  e.symm.toLinearEquiv.toLinearMap.comp
    ((LinearMap.inl ℝ ℝ ℝ).comp ((LinearMap.fst ℝ ℝ ℝ).comp e.toLinearEquiv.toLinearMap))

private theorem cut_eq (e : Frame) (x : X) : e (cut e x) = ((e x).1,0) :=
  e.apply_symm_apply _

private theorem combine (e : Frame) (x y : X) :
    e (y + cut e (x-y)) = ((e x).1,(e y).2) := by
  rw [map_add,cut_eq,map_sub]
  exact Prod.ext (by simp) (by simp)

private theorem mix_of_hull (h : Body A) (four : FourHull A) : ∃ e : Frame, Mix (cut e) A := by
  obtain ⟨e,c,eq⟩ := square_of_hull h (by simp) four
  have mem (x : X) : x ∈ A ↔ e x - c ∈ unitSquare := by
    rw [← eq]
    refine ⟨fun hx => ⟨x,hx,rfl⟩,?_⟩
    rintro ⟨y,hy,hxy⟩
    rwa [← e.injective (sub_left_inj.mp hxy)]
  refine ⟨e,fun x hx y hy => (mem _).mpr ?_⟩
  rw [combine]
  exact ⟨((mem x).mp hx).1,((mem y).mp hy).2⟩

private theorem interval {A : Set ℝ} (k : IsCompact A) (v : Convex ℝ A)
    (n : A.Nonempty) (s : -A = A) : ∃ a : ℝ, 0 ≤ a ∧ A = Icc (-a) a := by
  obtain ⟨a,ha,top⟩ := k.exists_isMaxOn n continuous_id.continuousOn
  have neg (x) (hx : x ∈ A) : -x ∈ A := by rw [← s]; exact neg_mem_neg.mpr hx
  have hi (x) (hx : x ∈ A) : x ≤ a := top hx
  have pos := neg_le_self_iff.mp (hi _ (neg a ha))
  refine ⟨a,pos,Subset.antisymm (fun x hx => ⟨neg_le.mp (hi _ (neg x hx)),hi x hx⟩) ?_⟩
  rw [← segment_eq_Icc (neg_le_self pos)]
  exact v.segment_subset (neg a ha) ha

private theorem from_mix (k : IsCompact A) (v : Convex ℝ A) (n : A.Nonempty)
    (sym : -A = A) (mix : Mix (cut e) A) : ∃ a b, InFrame e A a b := by
  have each (f : X →ₗ[ℝ] ℝ) : ∃ a : ℝ, 0 ≤ a ∧ f '' A = Icc (-a) a :=
    interval (k.image f.continuous_of_finiteDimensional) (v.linear_image f) (n.image f)
      (by rw [← Set.image_neg,sym])
  let p := (LinearMap.fst ℝ ℝ ℝ).comp e.toLinearEquiv.toLinearMap
  let q := (LinearMap.snd ℝ ℝ ℝ).comp e.toLinearEquiv.toLinearMap
  obtain ⟨a,ha,u⟩ := each p
  obtain ⟨b,hb,w⟩ := each q
  refine ⟨a,b,ha,hb,?_⟩
  rw [box,← u,← w]
  ext ⟨x,y⟩
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨⟨z,hz,congrArg Prod.fst h⟩,⟨z,hz,congrArg Prod.snd h⟩⟩
  rintro ⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩
  exact ⟨_,mix i hi j hj,combine e i j⟩

theorem frame_of_four (body : Body A) (sym : -A = A) (four : FourHull A) :
    ∃ (e : Frame) (a b : ℝ), InFrame e A a b := by
  obtain ⟨e,h⟩ := mix_of_hull body four
  exact ⟨e,from_mix body.compact body.convex (body.full.mono interior_subset) sym h⟩

private theorem coordinate (s : InFrame e A a b) (body : Body A) (mix : Mix r A)
    (id : ∀ x, r (r x) = r x) :
    (∀ x, (e (r x)).1 = 0) ∨ ∀ x, (e (r x)).1 = (e x).1 := by
  let p := (LinearMap.fst ℝ ℝ ℝ).comp e.toLinearEquiv.toLinearMap
  let w := e.symm (0,b)
  obtain ⟨ha,hb⟩ := s.pos body
  have mem (x : X) : x ∈ A ↔ e x ∈ box a b := by
    rw [← s.image]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,eq⟩ => e.injective eq ▸ h⟩
  let z := e.symm (a,0)
  have hz : z ∈ A := (mem _).mpr (by
    rw [show e z = (a,0) from e.apply_symm_apply _]
    exact ⟨⟨neg_le_self ha.le,le_rfl⟩,neg_nonpos.mpr hb.le,hb.le⟩)
  have ez : p z = a := congrArg Prod.fst (e.apply_symm_apply (a,0))
  have ew : e w = (0,b) := e.apply_symm_apply _
  have bound (y : X) (hy : z+y ∈ A) : p (r y) ≤ 0 := by
    have h := mix _ hy z hz
    rw [add_sub_cancel_left] at h
    have hi : p (z+r y) ≤ a := ((mem _).mp h).1.2
    rw [map_add,ez] at hi
    linarith
  have h₁ := bound w ((mem _).mpr (by
    rw [map_add,ew,show e z = (a,0) from e.apply_symm_apply _]
    simp [box,ha.le,hb.le]))
  have h₂ := bound (-w) ((mem _).mpr (by
    rw [map_add,map_neg,ew,show e z = (a,0) from e.apply_symm_apply _]
    simp [box,ha.le,hb.le]))
  rw [map_neg,map_neg] at h₂
  have pw : p (r w) = 0 := by linarith
  have ker (x) (hx : p x = 0) : p (r x) = 0 := by
    have eq : x = ((e x).2 / b) • w := by
      apply e.injective
      rw [map_smul,ew]
      exact Prod.ext (by simpa using (show (e x).1 = 0 from hx))
        (by simp [div_mul_cancel₀ _ hb.ne'])
    rw [eq,map_smul,map_smul,pw,smul_zero]
  by_cases all : ∀ x, p (r x) = 0
  · exact .inl all
  obtain ⟨y,ne⟩ := not_forall.mp all
  right
  intro x
  have h := ker (p x • r y - p (r y) • x) (by rw [map_sub,map_smul,map_smul]; simp [mul_comm])
  rw [map_sub,map_smul,map_smul,id,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  exact (mul_left_cancel₀ ne ((mul_comm _ _).trans (sub_eq_zero.mp h))).symm

private theorem align {d : Frame} (s : InFrame e A a b) (body : Body A)
    (ma : Mix (cut d) A) (mb : Mix (cut d) B) : Mix (cut e) B := by
  have id (x) : cut d (cut d x) = cut d x := by
    apply d.injective
    rw [cut_eq,cut_eq]
  have low := coordinate s body ma id
  have high : (∀ x, (e (cut d x)).2 = 0) ∨ ∀ x, (e (cut d x)).2 = (e x).2 :=
    coordinate s.swap body ma id
  rcases low with l|l <;> rcases high with h|h
  · have zero (x) : cut d x = 0 := e.injective (by rw [map_zero]; exact Prod.ext (l x) (h x))
    have no := cut_eq d (d.symm (1,0))
    rw [zero,map_zero,d.apply_symm_apply] at no
    exact (zero_ne_one (congrArg Prod.fst no)).elim
  · intro x hx y hy
    convert mb y hy x hx using 1
    apply e.injective
    rw [combine,map_add]
    apply Prod.ext
    · simp [l]
    simp [h]
  · have eq (x) : cut e x = cut d x := by
      apply e.injective
      rw [cut_eq]
      exact Prod.ext (l x).symm (h x).symm
    intro x hx y hy
    rw [eq]
    exact mb x hx y hy
  have same (x) : cut d x = x := e.injective (Prod.ext (l x) (h x))
  have no := cut_eq d (d.symm (0,1))
  rw [same,d.apply_symm_apply] at no
  exact (one_ne_zero (congrArg Prod.snd no)).elim

/-- All the opposite sections are in the frame of a single full member.
Only the nonzero summands need the four-vertex property. -/
theorem framed_opposite (grid : CentredGrid F G) (pairs : FourPairs F G)
    {j : G.idx} (body : Body (G.sets j)) (s : InFrame e (G.sets j) a b) : Framed e F := by
  have nz : G.sets j ≠ 0 := by
    intro bad
    have vol := Liu.vol_pos body
    rw [bad] at vol
    change 0 < MeasureTheory.volume.real {(0:X)} at vol
    simp [MeasureTheory.measureReal_def] at vol
  intro i
  have four : FourHull (F.sets i + G.sets j) := by
    by_cases zero : F.sets i = 0
    · rw [zero,zero_add]
      exact s.four
    exact pairs i j zero nz
  obtain ⟨d,h⟩ := mix_of_hull (grid.body i j) four
  have f := h.summand (F.shape i).isCompact (F.shape i).convex body.compact
    (body.full.mono interior_subset)
  rw [add_comm] at h
  have g := h.summand body.compact body.convex (F.shape i).isCompact (F.shape i).nonempty
  exact from_mix (F.shape i).isCompact (F.shape i).convex (F.shape i).nonempty
    (F.symmetric i) (align s body g f)

theorem InFrame.body (s : InFrame e A a b) (k : IsCompact A) (v : Convex ℝ A)
    (pa : 0 < a) (pb : 0 < b) : Body A := by
  have full : (interior (e.toHomeomorph '' A)).Nonempty := by
    change (interior (e '' A)).Nonempty
    rw [s.image,box,interior_prod_eq,interior_Icc,interior_Icc]
    exact ⟨(0,0),⟨neg_lt_zero.mpr pa,pa⟩,neg_lt_zero.mpr pb,pb⟩
  rw [← e.toHomeomorph.image_interior] at full
  exact ⟨v,k,full.of_image⟩

private theorem to_mix (s : InFrame e A a b) : Mix (cut e) A := by
  intro x hx y hy
  have a := mem_image_of_mem e hx
  have b := mem_image_of_mem e hy
  have mem : e (y + cut e (x-y)) ∈ e '' A := by
    rw [s.image] at a b ⊢
    rw [combine]
    exact ⟨a.1,b.2⟩
  obtain ⟨_,u,eq⟩ := mem
  exact e.injective eq ▸ u

/-- Two transverse rows determine the frame of every full column.
The column may be chosen independently of the one defining the rows. -/
theorem aligned_full (grid : CentredGrid F G) (pairs : FourPairs F G)
    (four : ∀ j, FourHull (G.sets j)) (two : TwoSegments e F)
    (j : G.idx) (h : (interior (G.sets j)).Nonempty) :
    ∃ a b, InFrame e (G.sets j) a b := by
  obtain ⟨a,b,pa,pb,⟨i,s⟩,⟨k,t⟩,_⟩ := two
  have body : Body (G.sets j) := ⟨(G.shape j).convex,(G.shape j).isCompact,h⟩
  obtain ⟨d,_,_,m⟩ := frame_of_four body (G.symmetric j) (four j)
  have f := framed_opposite grid pairs body m
  obtain ⟨_,_,u⟩ := f i
  obtain ⟨_,_,v⟩ := f k
  have box := s.add t
  have full := box.body ((F.shape i).isCompact.add (F.shape k).isCompact)
    ((F.shape i).convex.add (F.shape k).convex) (by simpa using pa) (by simpa using pb)
  exact from_mix body.compact body.convex (body.full.mono interior_subset)
    (G.symmetric j) (align box full (to_mix (u.add v)) (to_mix m))

end Matheron.DoubleTilt.Rectangles
