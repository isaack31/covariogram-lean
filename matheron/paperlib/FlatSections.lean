import GridReduction
import PlaneFactors

/-! Every nonpoint pair on the physical grid gives a genuine
factorization of the entire area transform of its centred sum. -/
open Set MeasureTheory ConvexBody Matheron.FourRays Matheron.Boundary Matheron.Liu Matheron.Mean
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)

/-- The outstanding analytic theorem concerns only planar polygons.
There are no growth, parity or reality restrictions on the factors. -/
def PolygonTest : Prop :=
  ∀ S : Set X, Body S → -S = S → FiniteHull S → ¬ FourHull S → EntireIrreducible S

/-- The good directions need only escape each prescribed pair of
lines through zero. The choice of factor may depend on the direction.
The translation is the sum of the two section centres. -/
def FiniteRayFactor (S : Set X) : Prop :=
  ∀ (t : X) (A B : (X →L[ℝ] ℂ) → ℂ),
    AnalyticOnNhd ℂ A univ → AnalyticOnNhd ℂ B univ →
    (∀ v, exponentialTransform (S + {t}) v = A v * B v) →
    ∀ x y : X, x ≠ 0 → y ≠ 0 → ∃ w : X, ⟪w,x⟫ ≠ 0 ∧ ⟪w,y⟫ ≠ 0 ∧
      ({z : ℂ | A (z • axis w) = 0}.Finite ∨ {z : ℂ | B (z • axis w) = 0}.Finite)

theorem common_axis {x y : X} (nx : x ≠ 0) (ny : y ≠ 0) :
    ∃ w : X, ⟪w,x⟫ ≠ 0 ∧ ⟪w,y⟫ ≠ 0 := by
  by_cases zero : ⟪x,y⟫ = 0
  · refine ⟨x+y,?_,?_⟩
    · rw [inner_add_left,real_inner_comm x y,zero,add_zero]
      exact (real_inner_self_pos.mpr nx).ne'
    rw [inner_add_left,zero,zero_add]
    exact (real_inner_self_pos.mpr ny).ne'
  exact ⟨x,(real_inner_self_pos.mpr nx).ne',zero⟩

theorem EntireIrreducible.finite_factor {S : Set X} (irr : EntireIrreducible S)
    (k : IsCompact S) : FiniteRayFactor S := by
  intro t A B aa ab eq x y nx ny
  obtain ⟨w,wx,wy⟩ := common_axis nx ny
  refine ⟨w,wx,wy,?_⟩
  rcases irr.translate k t A B aa ab eq with a | b
  · exact .inl (by simp [a])
  exact .inr (by simp [b])

def PolygonRayTest : Prop :=
  ∀ S : Set X, Body S → -S = S → FiniteHull S → ¬ FourHull S → FiniteRayFactor S

theorem PolygonTest.finite_rays (test : PolygonTest) : PolygonRayTest :=
  fun S b s h bad => (test S b s h bad).finite_factor b.compact

variable {m : ℕ → ℕ} {I J : Set (X × X)} {C : Family I} {T : Family J}
    {K L : Set E} {f g : V → ℂ} {p q : E} {φ : E ≃L[ℝ] Coords}

theorem RayFamily.point_of_finite_axes {S : Figure} {a : X} {F : X → ℂ → ℂ}
    (ray : RayFamily m ((S : Set X) + {a}) F) (hk : StrictMono m)
    (sym : -(S : Set X) = S) (fin : ∀ w, {z | F w z = 0}.Finite) :
    (S : Set X) = 0 := by
  apply Set.Subset.antisymm
  · intro x hx
    change x = 0
    by_contra ne
    have pos := (real_inner_self_pos.mpr ne).trans_le (inner_le_innerSupportFun x hx)
    exact (ray.infinite_zeros hk sym pos) (fin x)
  intro x hx
  change x = 0 at hx
  rw [hx]
  exact S.zero_mem_of_symmetric fun y hy => by
    change -y ∈ (S : Set X)
    rw [← sym]
    exact neg_mem_neg.mpr hy

theorem RayFamily.point_of_unit {S : Figure} {a : X} {F : X → ℂ → ℂ}
    (ray : RayFamily m ((S : Set X) + {a}) F) (hk : StrictMono m)
    (sym : -(S : Set X) = S) (unit : ∀ w z, F w z ≠ 0) : (S : Set X) = 0 := by
  exact ray.point_of_finite_axes hk sym (fun w => by simp [unit w])

private theorem witness {S : Figure} (sym : -(S : Set X) = S) (ne : (S : Set X) ≠ 0) :
    ∃ x : X, x ≠ 0 ∧ ∀ w : X, ⟪w,x⟫ ≠ 0 → 0 < S.innerSupportFun w := by
  have two : ∃ x ∈ (S : Set X), x ≠ 0 := by
    by_contra! h
    obtain ⟨y,hy⟩ := S.nonempty
    apply ne
    ext x
    exact ⟨h x,fun hx => (show x = 0 from hx).symm ▸ (h y hy ▸ hy)⟩
  obtain ⟨x,hx,nx⟩ := two
  refine ⟨x,nx,fun w nw => ?_⟩
  rw [real_inner_comm x w] at nw
  rcases lt_or_gt_of_ne nw with h|h
  · have neg : -x ∈ (S : Set X) := by rw [← sym]; exact neg_mem_neg.mpr hx
    exact lt_of_lt_of_le (by rw [inner_neg_left]; exact neg_pos.mpr h) (inner_le_innerSupportFun w neg)
  exact h.trans_le (inner_le_innerSupportFun w hx)

/-- Outside two exceptional lines both physical factors have
infinitely many zeros on the very same complexified direction. -/
theorem RayGrid.no_finite_factor (h : RayGrid K f g p q m φ C T) (hK : Body K)
    (fac : Factorization K L f g) (hk : StrictMono m) (grid : CentredGrid C T)
    (i : C.idx) (j : T.idx) (ci : C.sets i ≠ 0) (tj : T.sets j ≠ 0) :
    ¬ FiniteRayFactor (C.sets i + T.sets j) := by
  intro irr
  obtain ⟨_,_,_,_,rows⟩ := h
  obtain ⟨F,G,u,v,prod⟩ := (rows i j).families hK fac
  have body := grid.body i j
  let t := C.shift i + T.shift j
  obtain ⟨A,B,aa,ab,eq,left,right⟩ := u.entire_product (SignedCaps.shifted body t) v
    (fun w z => by rw [prod,add_add_add_comm,singleton_add_singleton])
  obtain ⟨x,nx,hx⟩ := witness (C.symmetric i) ci
  obtain ⟨y,ny,hy⟩ := witness (T.symmetric j) tj
  obtain ⟨w,wx,wy,finite⟩ := irr t A B aa ab eq x y nx ny
  rcases finite with a|b
  · exact (u.infinite_zeros hk (C.symmetric i) (hx w wx)) (a.subset (left w))
  exact (v.infinite_zeros hk (T.symmetric j) (hy w wy)) (b.subset (right w))

/-- An irreducible transform is incompatible with positive width of
both summands, even when their positive directions differ. -/
theorem RayGrid.reducible (h : RayGrid K f g p q m φ C T) (hK : Body K)
    (fac : Factorization K L f g) (hk : StrictMono m) (grid : CentredGrid C T)
    (i : C.idx) (j : T.idx) (ci : C.sets i ≠ 0) (tj : T.sets j ≠ 0) :
    ¬ EntireIrreducible (C.sets i + T.sets j) := by
  exact fun irr => h.no_finite_factor hK fac hk grid i j ci tj
    (irr.finite_factor (grid.body i j).compact)

def FourPairs (C : Family I) (T : Family J) : Prop :=
  ∀ i j, C.sets i ≠ 0 → T.sets j ≠ 0 → FourHull (C.sets i + T.sets j)

theorem FourPairs.swap (h : FourPairs C T) : FourPairs T C := by
  intro j i n m
  rw [add_comm]
  exact h i j m n

/-- This implication does not need the first-variation test. A fixed
family consisting of points has no pair to which the assertion applies. -/
theorem RayGrid.four_pairs_of_finite_axes (h : RayGrid K f g p q m φ C T) (hK : Body K)
    (fac : Factorization K L f g) (hk : StrictMono m) (grid : CentredGrid C T)
    (rest : RemainingCases C T) (test : PolygonRayTest) : FourPairs C T := by
  intro i j ci tj
  have two : C.Polygonal ∧ T.Polygonal := by
    rcases rest with u|u|⟨_,_,a⟩
    · exact u.shapes.resolve_left fun z => ci (z i)
    · exact (u.shapes.resolve_left fun z => tj (z j)).symm
    exact a
  obtain ⟨A,finA,eA⟩ := two.1 i
  obtain ⟨B,finB,eB⟩ := two.2 j
  have hull : FiniteHull (C.sets i + T.sets j) :=
    ⟨A+B,finA.add finB,by rw [eA,eB,convexHull_add]⟩
  by_contra bad
  exact h.no_finite_factor hK fac hk grid i j ci tj
    (test _ (grid.body i j) (CentredGrid.symmetry C T i j) hull bad)

theorem RayGrid.four_pairs (h : RayGrid K f g p q m φ C T) (hK : Body K)
    (fac : Factorization K L f g) (hk : StrictMono m) (grid : CentredGrid C T)
    (rest : RemainingCases C T) (test : PolygonTest) : FourPairs C T := by
  exact h.four_pairs_of_finite_axes hK fac hk grid rest test.finite_rays

/-- In the fixed nonpoint case the moving family has empty interior
at every retained contact. -/
theorem FixedCase.thin_of_four (h : FixedCase C T) (grid : CentredGrid C T)
    (pairs : FourPairs C T) (extent : ¬ C.Points) (j : T.idx) :
    interior (T.sets j) = ∅ := by
  obtain ⟨i,ci⟩ := not_forall.mp extent
  by_contra ne
  have wide : Body (T.sets j) :=
    ⟨(T.shape j).convex,(T.shape j).isCompact,nonempty_iff_ne_empty.mpr ne⟩
  have tj : T.sets j ≠ 0 := by
    intro z
    have pos := vol_pos wide
    rw [z] at pos
    change 0 < MeasureTheory.volume.real ({0} : Set X) at pos
    simp [measureReal_def] at pos
  exact h.no_four i j wide (grid.body i j) (pairs i j ci tj)

/-- A fixed model of positive extent must have interior, so it
cannot be a segment. This step does not use the first variation. -/
theorem FixedCase.solid_of_four (h : FixedCase C T) (grid : CentredGrid C T)
    (pairs : FourPairs C T) (i : C.idx) (ci : C.sets i ≠ 0) : Body (C.sets i) := by
  obtain ⟨s,hs⟩ := (dense_of_mem_residual T.generic).nonempty
  let j := T.plus ⟨s,hs⟩
  have thin := h.thin_of_four grid pairs (fun p => ci (p i)) j
  exact ⟨(C.shape i).convex,(C.shape i).isCompact,
    (h.full i j).resolve_right (by rw [thin]; exact not_nonempty_empty)⟩

end Matheron.DoubleTilt
