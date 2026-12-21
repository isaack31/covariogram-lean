import OppositeGrowth

/-! A mixed estimate at two support-normalized directions would
force the contact alternative. Conversely, an obstruction in the
physical grid forces excess growth despite the branch assignment. -/
open Set Filter ConvexBody Matheron.Boundary Matheron.Liu Matheron.Mean
  Matheron.Spectrum Matheron.FourRays
open scoped Real RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {A B T : Figure} {a b : X} {m : ℕ → ℕ}

private theorem from_level (sa : -(A : Set X) = A)
    (pos : ∀ u : X, u ≠ 0 → 0 < T.innerSupportFun u)
    (cmp : ∀ u v, T.innerSupportFun u = 1 → T.innerSupportFun v = 1 →
      A.innerSupportFun u ≤ A.innerSupportFun v) :
    ∃ c : ℝ, (A : Set X) = c • (T : Set X) := by
  let N (u : X) := (T.innerSupportFun u)⁻¹ • u
  have one (u) (hu : u ≠ 0) : T.innerSupportFun (N u) = 1 := by
    unfold N
    rw [innerSupportFun_smul_of_nonneg _ _ (inv_nonneg.mpr (pos u hu).le),
      inv_mul_cancel₀ (pos u hu).ne']
  obtain ⟨v,hv⟩ := exists_ne (0:X)
  let c := A.innerSupportFun (N v)
  have nn : 0 ≤ c := by
    have h0 := A.zero_mem_of_symmetric fun x hx => by
      change -x ∈ (A : Set X)
      rw [← sa]
      exact neg_mem_neg.mpr hx
    simpa only [c,inner_zero_left] using inner_le_innerSupportFun (N v) h0
  refine ⟨c,?_⟩
  have val : A = c • T := by
    apply eq_support
    intro u hu
    have eq : A.innerSupportFun (N u) = c := le_antisymm
      (cmp _ _ (one u hu) (one v hv)) (cmp _ _ (one v hv) (one u hu))
    unfold N at eq
    rw [innerSupportFun_smul_of_nonneg _ _ (inv_nonneg.mpr (pos u hu).le),
      ← div_eq_inv_mul,div_eq_iff (pos u hu).ne'] at eq
    rw [scale_support _ nn,eq]
  rw [val,coe_smul]

theorem BranchData.dilates (data : BranchData m A B a b) (hk : StrictMono m)
    (sa : -(A : Set X) = A) (sb : -(B : Set X) = B) (bound : MixedBound (A+B) data.F data.G) :
    (∃ c : ℝ, (A : Set X) = c • ((A : Set X) + (B : Set X))) ∧
    (∃ c : ℝ, (B : Set X) = c • ((A : Set X) + (B : Set X))) := by
  have top {u v : X} (hu : (A+B).innerSupportFun u = 1) (hv : (A+B).innerSupportFun v = 1) :=
    mixed_support hk data.left data.right sa sb bound hu hv
  rw [← coe_add]
  constructor
  · apply from_level sa data.law.pos
    intro u v hu hv
    have le := top hu hv
    rw [innerSupportFun_add] at hv
    exact le_of_add_le_add_right (le.trans_eq hv.symm)
  · apply from_level sb data.law.pos
    intro u v hu hv
    have le := top hv hu
    rw [innerSupportFun_add] at hv
    exact le_of_add_le_add_left (le.trans_eq hv.symm)

local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)
variable {φ : E ≃L[ℝ] Coords} {K L : Set E} {p q : E}
    {f g : V → ℂ} {I J : Set (X × X)} {C : Family I} {D : Family J}

/-- Failure forces a nonpolygonal sum and a violation on two
directions for the very same pair of assigned factors. -/
def ExcessPair (m : ℕ → ℕ) (C : Family I) (D : Family J) (i : C.idx) (j : D.idx) :=
  ¬ FiniteHull (C.sets i + D.sets j) ∧
  ∃ data : BranchData m (C.shape i) (D.shape j) (C.shift i) (D.shift j),
    ∃ (u v : X) (c : ℝ), (C.shape i + D.shape j).innerSupportFun u = 1 ∧
      (C.shape i + D.shape j).innerSupportFun v = 1 ∧ 2 < c ∧
      ∃ᶠ t : ℝ in atTop, c*t < oppositeLog data.F u t + oppositeLog data.G v t

theorem RayGrid.excess (h : RayGrid K f g p q m φ C D) (hK : Body K)
    (fac : Factorization K L f g) (hk : StrictMono m) (grid : CentredGrid C D)
    {i : C.idx} {j : D.idx} (fail : ¬ ContactAlternative (C.sets i) (D.sets j)) :
    ExcessPair m C D i j := by
  have bad : ¬ FiniteHull (C.sets i + D.sets j) := fun fin => fail fun inf => (inf fin).elim
  obtain ⟨data⟩ := h.branches hK fac grid i j bad
  have no : ¬ MixedBound (C.shape i + D.shape j) data.F data.G :=
    fun bd => fail fun _ => data.dilates hk (C.symmetric i) (D.symmetric j) bd
  unfold MixedBound at no
  push Not at no
  obtain ⟨u,v,hu,hv,c,hc,high⟩ := no
  exact ⟨bad,data,u,v,c,hu,hv,hc,high⟩

theorem RayGrid.excess_rows (h : RayGrid K f g p q m φ C D) (hK : Body K)
    (fac : Factorization K L f g) (hk : StrictMono m) (grid : CentredGrid C D)
    (left : ¬ C.Fixed) (right : ¬ D.Fixed) (bad : ¬ (C.Polygonal ∧ D.Polygonal)) :
    (∀ i, C.sets i ≠ 0 → ∃ j, ExcessPair m C D i j) ∨
    (∀ j, D.sets j ≠ 0 → ∃ i, ExcessPair m C D i j) := by
  rcases grid.failed_rows left right bad with r|r
  · exact Or.inl fun i hi => (r i hi).imp fun _ => h.excess hK fac hk grid
  exact Or.inr fun j hj => (r j hj).imp fun _ no =>
    h.excess hK fac hk grid fun alt => no alt.swap

end Matheron.DoubleTilt
