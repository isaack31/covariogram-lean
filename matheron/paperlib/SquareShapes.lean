import FlatProfiles
import SharedLines

/-! A planar convex body which is the hull of two antipodal pairs
admits affine coordinates on the unit square. If each summand is
constant in at least one of those coordinates, the summands are the
two full edges up to translation and exchange. -/
open Set Module Matheron.FourRays
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "Pair" => ℝ × ℝ
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D U T : Set E}

theorem square_of_hull [FiniteDimensional ℝ E] (body : Body D) (dim : finrank ℝ E = 2) (h : FourHull D) :
    ∃ (e : E ≃L[ℝ] Pair) (c : Pair), (fun y => e y - c) '' D = unitSquare := by
  obtain ⟨p,q,h⟩ := h
  let L : Pair →ₗ[ℝ] E := (LinearMap.fst ℝ ℝ ℝ).smulRight (p+q) +
    (LinearMap.snd ℝ ℝ ℝ).smulRight (p-q)
  let r : ℝ := 1/2
  let I := Icc (-r) r
  have fills : L '' (I ×ˢ I) = D := by
    have corners : ({-r,r} : Set ℝ) ×ˢ ({-r,r} : Set ℝ) =
        {(r,r),(r,-r),(-r,-r),(-r,r)} := by
      ext ⟨x,y⟩
      simp only [mem_prod,mem_insert_iff,mem_singleton_iff,Prod.mk.injEq]
      tauto
    have a : L (r,r) = p := by
      change r • (p+q) + r • (p-q) = p
      unfold r
      module
    have b : L (r,-r) = q := by
      change r • (p+q) + (-r) • (p-q) = q
      unfold r
      module
    have c : L (-r,-r) = -p := by rw [← a]; exact map_neg L (r,r)
    have d : L (-r,r) = -q := by
      rw [← b,← map_neg]
      simp
    unfold I
    rw [← segment_eq_Icc (show -r ≤ r by unfold r; norm_num),← convexHull_pair,
      ← convexHull_prod,corners,L.image_convexHull,h]
    simp only [image_insert_eq,image_singleton,a,b,c,d]
  have sur : Function.Surjective L := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_nonempty_interior'
    have sub : D ⊆ LinearMap.range L := by rw [← fills]; exact image_subset_range _ _
    exact body.full.mono (interior_mono sub)
  have size : finrank ℝ Pair = finrank ℝ E := by rw [dim]; simp
  let f := (LinearEquiv.ofBijective L
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank size).mpr sur,sur⟩).toContinuousLinearEquiv
  refine ⟨f.symm,(-r,-r),?_⟩
  change f '' (I ×ˢ I) = D at fills
  rw [← fills,image_image]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  ext ⟨x,y⟩
  have inv (z : Pair) : z ∈ (fun a : Pair => a-(-r,-r)) '' (I ×ˢ I) ↔
      z+(-r,-r) ∈ I ×ˢ I := by
    constructor
    · rintro ⟨a,ha,rfl⟩
      simpa using ha
    · exact fun hz => ⟨_,hz,add_sub_cancel_right _ _⟩
  rw [inv]
  simp only [unitSquare,I,mem_prod,mem_Icc,Prod.fst_add,Prod.snd_add]
  have shift (t : ℝ) : (-r ≤ t + -r ∧ t + -r ≤ r) ↔ (0 ≤ t ∧ t ≤ 1) := by
    unfold r
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  exact and_congr (shift x) (shift y)

/-- In square coordinates the two sets are the whole adjacent edges,
with their own origins. -/
def AdjacentEdges (e : E ≃L[ℝ] Pair) (U T : Set E) : Prop :=
  ∃ p ∈ U, ∃ q ∈ T,
    (fun u => e u - e p) '' U = Icc (0:ℝ) 1 ×ˢ ({0} : Set ℝ) ∧
    (fun t => e t - e q) '' T = ({0} : Set ℝ) ×ˢ Icc (0:ℝ) 1

def FixedOn (U : Set E) (x : E → ℝ) : Prop :=
  ∀ p ∈ U, ∀ q ∈ U, x p = x q

variable {e : E ≃L[ℝ] Pair} {c : Pair}

private theorem edge_pair (sq : (fun y => e y - c) '' (U+T) = unitSquare)
    (low : FixedOn U (fun x => (e x).2)) (left : FixedOn T (fun x => (e x).1)) :
    AdjacentEdges e U T := by
  have get {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
      ∃ u ∈ U, ∃ v ∈ T, e (u+v)-c = (a,b) := by
    have mem : (a,b) ∈ unitSquare := ⟨ha,hb⟩
    rw [← sq] at mem
    obtain ⟨_,⟨u,hu,v,hv,rfl⟩,eq⟩ := mem
    exact ⟨u,hu,v,hv,eq⟩
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  obtain ⟨p,hp,q,hq,eq⟩ := get z z
  have origin : c = e p + e q := by rw [map_add] at eq; exact (sub_eq_zero.mp eq).symm
  have coords (u) (hu : u ∈ U) (v) (hv : v ∈ T) :
      e (u+v) - c = ((e u).1 - (e p).1,(e v).2 - (e q).2) := by
    rw [map_add,origin]
    ext
    · simp [left v hv q hq]
    · simp [low u hu p hp]
  have mem (u) (hu : u ∈ U) (v) (hv : v ∈ T) : e (u+v) - c ∈ unitSquare :=
    sq ▸ mem_image_of_mem (fun y => e y - c) (show u+v ∈ U+T from ⟨u,hu,v,hv,rfl⟩)
  refine ⟨p,hp,q,hq,?_,?_⟩
  · ext ⟨a,b⟩
    constructor
    · rintro ⟨u,hu,h⟩
      rw [← h]
      have m := mem u hu q hq
      rw [coords u hu q hq] at m
      exact ⟨m.1,sub_eq_zero.mpr (low u hu p hp)⟩
    · rintro ⟨ha,hb⟩
      obtain ⟨u,hu,v,hv,h⟩ := get ha z
      rw [coords u hu v hv] at h
      exact ⟨u,hu,Prod.ext (Prod.mk.inj h).1 ((sub_eq_zero.mpr (low u hu p hp)).trans
        (mem_singleton_iff.mp hb).symm)⟩
  · ext ⟨a,b⟩
    constructor
    · rintro ⟨v,hv,h⟩
      rw [← h]
      have m := mem p hp v hv
      rw [coords p hp v hv] at m
      exact ⟨sub_eq_zero.mpr (left v hv q hq),m.2⟩
    · rintro ⟨ha,hb⟩
      obtain ⟨u,hu,v,hv,h⟩ := get z hb
      rw [coords u hu v hv] at h
      exact ⟨v,hv,Prod.ext ((sub_eq_zero.mpr (left v hv q hq)).trans
        (mem_singleton_iff.mp ha).symm) (Prod.mk.inj h).2⟩

private theorem not_fixed_sum (φ : Pair →ₗ[ℝ] ℝ)
    (sq : (fun y => e y - c) '' (U+T) = unitSquare)
    (x : Pair) (mem : x ∈ unitSquare) (ne : φ x ≠ φ 0)
    (hu : FixedOn U (fun y => φ (e y))) (ht : FixedOn T (fun y => φ (e y))) : False := by
  have z : (0 : Pair) ∈ unitSquare := ⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩
  rw [← sq] at mem z
  obtain ⟨_,⟨p,hp,q,hq,rfl⟩,rfl⟩ := mem
  obtain ⟨_,⟨u,hu',v,hv,rfl⟩,eq⟩ := z
  change e (u+v)-c = 0 at eq
  apply ne
  change φ (e (p+q)-c) = φ 0
  rw [← eq,map_sub,map_sub,map_add e,map_add e,map_add,map_add]
  exact congrArg (· - φ c) (congrArg₂ (· + ·) (hu p hp u hu') (ht q hq v hv))

theorem adjacent_of_fixed (sq : (fun y => e y - c) '' (U+T) = unitSquare)
    (a : FixedOn U (fun x => (e x).1) ∨ FixedOn U (fun x => (e x).2))
    (b : FixedOn T (fun x => (e x).1) ∨ FixedOn T (fun x => (e x).2)) :
    AdjacentEdges e U T ∨ AdjacentEdges e T U := by
  have one : ((1,1) : Pair) ∈ unitSquare := ⟨⟨zero_le_one,le_rfl⟩,⟨zero_le_one,le_rfl⟩⟩
  rcases a with a|a <;> rcases b with b|b
  · exact (not_fixed_sum (LinearMap.fst ℝ ℝ ℝ) sq _ one one_ne_zero a b).elim
  · exact Or.inr (edge_pair (by rw [add_comm]; exact sq) b a)
  · exact Or.inl (edge_pair sq a b)
  · exact (not_fixed_sum (LinearMap.snd ℝ ℝ ℝ) sq _ one one_ne_zero a b).elim

end Matheron.Boundary
