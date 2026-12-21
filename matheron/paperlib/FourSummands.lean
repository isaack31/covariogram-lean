import FlatSections

/-! If two centrally symmetric summands give a parallelogram, the
two pairs of opposite vertices already generate each summand.
The point and segment cases are included. -/
open Set Matheron.FourRays Matheron.Boundary Matheron.Liu Matheron.Mean
open scoped Pointwise
noncomputable section

namespace Matheron.FourRays
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : Set E}

theorem FourHull.summand (h : FourHull (A+B)) (a : Convex ℝ A) (b : Convex ℝ B)
    (k : IsCompact B) (sa : -A = A) (sb : -B = B) : FourHull A := by
  obtain ⟨p,q,e⟩ := h
  have ends : ({p,q,-p,-q} : Set E) ⊆ A+B := e.symm ▸ subset_convexHull ℝ _
  obtain ⟨u,hu,v,hv,rfl⟩ := ends (by simp : p ∈ ({p,q,-p,-q} : Set E))
  obtain ⟨x,hx,y,hy,rfl⟩ := ends (by simp : q ∈ ({u+v,q,-(u+v),-q} : Set E))
  let D : Set E := {u,x,-u,-x}
  have neg {J : Set E} (s : -J = J) {z : E} (m : z ∈ J) : -z ∈ J :=
    s ▸ neg_mem_neg.mpr m
  have d : D ⊆ A := by
    intro z hz
    simp only [D,mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact hu
    · exact hx
    · exact neg sa hu
    · exact neg sa hx
  have fin : D.Finite := by simp [D]
  refine ⟨u,x,Subset.antisymm ?_ (convexHull_min d a)⟩
  apply Fibre.cancel_subset (fin.isCompact_convexHull ℝ) (convex_convexHull ℝ _) k ⟨v,hv⟩
  rw [e]
  refine convexHull_min ?_ ((convex_convexHull ℝ _).add b)
  intro z hz
  simp only [mem_insert_iff,mem_singleton_iff] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ⟨u,subset_convexHull ℝ D (by simp [D]),v,hv,rfl⟩
  · exact ⟨x,subset_convexHull ℝ D (by simp [D]),y,hy,rfl⟩
  · exact ⟨-u,subset_convexHull ℝ D (by simp [D]),-v,neg sb hv,(neg_add u v).symm⟩
  · exact ⟨-x,subset_convexHull ℝ D (by simp [D]),-y,neg sb hy,(neg_add x y).symm⟩

end Matheron.FourRays

namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)
variable {I J : Set (X × X)} {C : Family I} {T : Family J}

theorem FourPairs.left (h : FourPairs C T) (extent : ¬ T.Points) (i : C.idx) :
    FourHull (C.sets i) := by
  obtain ⟨j,tj⟩ := not_forall.mp extent
  by_cases ci : C.sets i = 0
  · refine ⟨0,0,?_⟩
    rw [ci]
    change ({(0:X)} : Set X) = _
    simp
  exact (h i j ci tj).summand (C.shape i).convex (T.shape j).convex (T.shape j).isCompact
    (C.symmetric i) (T.symmetric j)

/-- Two explicit planar inputs suffice for a uniform four-vertex
bound, without deleting any additional rows or columns. -/
theorem RayGrid.four_hulls {m : ℕ → ℕ} {K L : Set E} {f g : V → ℂ}
    {p q : E} {φ : E ≃L[ℝ] Coords} (h : RayGrid K f g p q m φ C T)
    (hK : Body K) (fac : Factorization K L f g) (hk : StrictMono m)
    (grid : CentredGrid C T) (rest : RemainingCases C T) (test : PolygonTest)
    (variation : ∀ S : Set X, Body S → -S = S → ¬ FourHull S → PlaneTest S) :
    (∀ i, FourHull (C.sets i)) ∧ (∀ j, FourHull (T.sets j)) ∧ FourPairs C T := by
  obtain ⟨u,v,_⟩ := rest.finite_of_variation grid variation
  have pairs := h.four_pairs hK fac hk grid rest test
  exact ⟨pairs.left v,pairs.swap.left u,pairs⟩

end Matheron.DoubleTilt
