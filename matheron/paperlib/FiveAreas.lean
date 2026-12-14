import BoundaryWitness
import Mathlib.Analysis.Convex.Combination

open Set Module MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆}

private theorem triangle_rank (a b c : E₆) :
    finrank ℝ (directions (convexHull ℝ {a,b,c})) ≤ 2 := by
  let S := Submodule.span ℝ ({b-a,c-a} : Set E₆)
  have convex : Convex ℝ {x | x-a ∈ S} := by
    intro x hx y hy s t hs ht eq
    change s • x + t • y - a ∈ S
    rw [show s • x + t • y - a = s • (x-a) + t • (y-a) by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,eq,one_smul]]
    exact S.add_mem (S.smul_mem s hx) (S.smul_mem t hy)
  have sub : convexHull ℝ {a,b,c} ⊆ {x | x-a ∈ S} := by
    apply convexHull_min _ convex
    intro x hx
    change x-a ∈ S
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · simp
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  have le : directions (convexHull ℝ {a,b,c}) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change x-y ∈ S
    rw [show x-y = (x-a)-(y-a) by abel]
    exact S.sub_mem (sub hx) (sub hy)
  apply (Submodule.finrank_mono le).trans
  apply (finrank_span_le_ncard _ (by simp)).trans
  by_cases e : b-a = c-a
  · simp [e]
  · exact (ncard_pair e).le

/-- The three fibres over the triangle's vertices generate the summand.
In particular the condition holds when every vertex of a polytope lies
on one of the three fibres. -/
def TriangleHull (P : Set E₆) (S : Submodule ℝ E₆) (a b c : E₆) : Prop :=
  P = convexHull ℝ ({x | x ∈ P ∧ x-a ∈ S} ∪ {x | x ∈ P ∧ x-b ∈ S} ∪
                    {x | x ∈ P ∧ x-c ∈ S})

/-- Three vertex areas and the areas over the midpoints of the two
edges through a suffice. Only upper bounds are needed at the midpoints.
All five sections use the same compact convex thickening. -/
theorem product_of_five_areas (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (sum : K = P+Q) (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    {a b c : E₆} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hull : TriangleHull P (directions Q) a b c)
    {T : Set ↥(directions P ⊓ directions Q : Submodule ℝ E₆)}
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    (pos : 0 < area P T a) (ab : area P T b = area P T a) (ac : area P T c = area P T a)
    (mb : area P T ((1/2:ℝ) • a + (1/2:ℝ) • b) ≤ area P T a)
    (mc : area P T ((1/2:ℝ) • a + (1/2:ℝ) • c) ≤ area P T a) : ProductPair K L := by
  let S := directions Q
  let W := directions P ⊓ S
  let C := W.subtype '' sectionAt P W a
  have move (x) (hx : x ∈ P) (edge : area P T x = area P T a)
      (mid : area P T ((1/2:ℝ) • a + (1/2:ℝ) • x) ≤ area P T a) :
      ∃ w, {u | u ∈ P ∧ u-x ∈ S} = {w} + C := by
    have vol (y) : volume (sectionAt P W y + T) = ENNReal.ofReal (area P T y) := by
      rw [area,measureReal_def,ENNReal.ofReal_toReal
        ((section_compact k _ y).add kt).measure_lt_top.ne]
    obtain ⟨u,j⟩ := translates_of_midpoint (S := W) (a := a) (x := x) k v kt vt nt
      (by rw [vol]; exact (ENNReal.ofReal_pos.mpr pos).ne')
      (by rw [vol,vol,edge]) (by rw [vol,vol]; exact ENNReal.ofReal_le_ofReal mid)
    refine ⟨x+u,?_⟩
    rw [section_coset P S hx,j,image_add,image_singleton,← add_assoc,singleton_add_singleton]
    rfl
  obtain ⟨y,ey⟩ := move b hb ab mb
  obtain ⟨z,ez⟩ := move c hc ac mc
  have ea : {x | x ∈ P ∧ x-a ∈ S} = {a}+C := section_coset P S ha
  have vc : Convex ℝ C := (section_convex v W a).linear_image W.subtype
  let R := convexHull ℝ {z,y,a}
  have split : P = R+C := by
    unfold TriangleHull at hull
    rw [ea,ey,ez,← union_add,← union_add,convexHull_add,vc.convexHull_eq] at hull
    simpa [R] using hull
  have inc : directions (C+Q) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨_,⟨u,_,rfl⟩,x,hx,rfl⟩,_,⟨_,⟨w,_,rfl⟩,t,ht,rfl⟩,rfl⟩
    change (u:E₆)+x-((w:E₆)+t) ∈ S
    rw [show (u:E₆)+x-((w:E₆)+t) = ((u:E₆)-w)+(x-t) by abel]
    exact S.add_mem (S.sub_mem u.property.2 w.property.2) (Submodule.subset_span ⟨x,hx,t,ht,rfl⟩)
  rw [split,add_assoc] at sum
  have top : directions R ⊔ S = ⊤ :=
    top_unique ((directions_sup_of_sum hK sum).ge.trans (sup_le_sup_left inc _))
  have count := Submodule.finrank_sup_add_finrank_inf_eq (directions R) S
  have small : finrank ℝ (directions R) ≤ 2 := triangle_rank z y a
  have rank : finrank ℝ S = 4 := dq
  rw [top,finrank_top,finrank_euclideanSpace_fin] at count
  have dis : Disjoint (directions R) S :=
    disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega))
  exact productPair_of_splits hK hL eq bad
    (Splits.of_sum hK sum inc dis (four_proper dq).1 (four_proper dq).2)

end Matheron.Boundary
