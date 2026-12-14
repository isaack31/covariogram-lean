import Radius
import Mathlib.Analysis.Normed.Module.Convex
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron
namespace Products

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

abbrev Pair (E F : Type) := WithLp 2 (E × F)

local instance pairMeas : MeasurableSpace (Pair E F) := borel _
local instance pairBorel : BorelSpace (Pair E F) := ⟨rfl⟩

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [NormedAddCommGroup E] [NormedAddCommGroup F] in
private theorem extPair {x y : Pair E F} (a : x.fst = y.fst) (b : x.snd = y.snd) :
    x = y := congrArg (WithLp.toLp 2) (show x.ofLp = y.ofLp from Prod.ext a b)

/-- Reflect only the second factor. -/
def flip : Pair E F ≃ₗᵢ[ℝ] Pair E F where
  toFun x := WithLp.toLp 2 (x.fst, -x.snd)
  invFun x := WithLp.toLp 2 (x.fst, -x.snd)
  left_inv x := by apply extPair <;> simp
  right_inv x := by apply extPair <;> simp
  map_add' x y := by apply extPair <;> simp [add_comm]
  map_smul' c x := by apply extPair <;> simp
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [WithLp.prod_norm_sq_eq_of_L2]

@[simp] theorem flip_fst (x : Pair E F) : (flip x).fst = x.fst := rfl
@[simp] theorem flip_snd (x : Pair E F) : (flip x).snd = -x.snd := rfl

def box (A : Set E) (C : Set F) : Set (Pair E F) := {y | y.fst ∈ A ∧ y.snd ∈ C}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Reflection about the moving midpoint of the second factor takes
one overlap to the other, preserving the actual Euclidean volume. -/
theorem covariogram_flip {A : Set E} {C : Set F} (h : Body (box A C)) :
    covariogram (box A C) = covariogram (flip ⁻¹' box A C) := by
  funext x
  let w : Pair E F := WithLp.toLp 2 (0, x.snd)
  have he : overlap (flip ⁻¹' box A C) x =
      flip ⁻¹' ((fun y => y + w) ⁻¹' overlap (box A C) x) := by
    ext y
    change ((flip y).fst ∈ A ∧ (flip y).snd ∈ C) ∧
        ((flip (y-x)).fst ∈ A ∧ (flip (y-x)).snd ∈ C) ↔
      ((flip y + w).fst ∈ A ∧ (flip y + w).snd ∈ C) ∧
        ((flip y + w - x).fst ∈ A ∧ (flip y + w - x).snd ∈ C)
    simp only [flip_fst, flip_snd,
      WithLp.add_fst, WithLp.add_snd, WithLp.sub_fst, WithLp.sub_snd, w, WithLp.toLp_fst,
      WithLp.toLp_snd, add_zero, add_sub_cancel_right]
    rw [neg_sub, ← sub_eq_neg_add]
    tauto
  have hm : IsClosed ((fun y => y + w) ⁻¹' overlap (box A C) x) := (h.closedOverlap x).preimage
    (continuous_id.add (continuous_const (y := w)))
  unfold covariogram
  rw [he, flip.measurePreserving.measure_preimage hm.measurableSet.nullMeasurableSet,
    measure_preimage_add_right]


omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private theorem interior_of_unit {S : Set E} (h : closedBall (0 : E) 1 ⊆ S) :
    (interior S).Nonempty :=
  ⟨0, interior_maximal (ball_subset_closedBall.trans h) isOpen_ball (mem_ball_self one_pos)⟩

/-- A ball of radius R cut at a fixed positive distance from its centre. -/
def cut (u : E) (R : ℝ) : Set E := closedBall 0 R ∩ {x | ⟪u, x⟫ ≤ 1}

omit [FiniteDimensional ℝ E] in
private theorem cut_unit {u : E} (hu : ‖u‖ = 1) {R : ℝ} (hR : 1 < R) :
    closedBall (0 : E) 1 ⊆ cut u R := by
  intro x hx
  refine ⟨closedBall_subset_closedBall hR.le hx, ?_⟩
  have hn := real_inner_le_norm u x
  rw [hu, one_mul] at hn
  exact hn.trans (by simpa [mem_closedBall, dist_zero_right] using hx)

private theorem cut_body {u : E} (hu : ‖u‖ = 1) {R : ℝ} (hR : 1 < R) : Body (cut u R) := by
  refine ⟨(convex_closedBall _ _).inter ?_, (isCompact_closedBall _ _).inter_right ?_,
    interior_of_unit (cut_unit hu hR)⟩
  · exact convex_halfSpace_le (innerSL ℝ u).toLinearMap.isLinear 1
  · exact isClosed_le (innerSL ℝ u).continuous continuous_const

omit [FiniteDimensional ℝ E] in
/-- Two antipodal points on the uncut sphere force any symmetry centre to be zero.
The opposite point to −R u is missing. -/
private theorem cut_no_centre {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) {R : ℝ} (hR : 1 < R) (a : E)
    (hc : ∀ x ∈ cut u R, a - x ∈ cut u R) : False := by
  have h0 : 0 < R := zero_lt_one.trans hR
  have ns : ∀ x : E, ‖x‖ = 1 → ‖R • x‖ = R := by
    intro x hx
    rw [norm_smul, Real.norm_of_nonneg h0.le, hx, mul_one]
  have hp : R • v ∈ cut u R := by
    simp [cut, mem_closedBall, ns v hv, real_inner_smul_right, huv]
  have hm : -(R • v) ∈ cut u R := by
    simp [cut, mem_closedBall, ns v hv, real_inner_smul_right, huv]
  have bs (x : E) (hx : x ∈ cut u R) : ‖a - x‖ ^ 2 ≤ R ^ 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) h0.le).mpr
    simpa [mem_closedBall] using (hc x hx).1
  have bp := bs _ hp
  have bm := bs _ hm
  rw [norm_sub_sq_real, ns v hv] at bp
  rw [sub_neg_eq_add, norm_add_sq_real, ns v hv] at bm
  have za : a = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg a])
  have endPt : -(R • u) ∈ cut u R := by
    refine ⟨mem_closedBall.mpr (by rw [dist_zero_right,norm_neg,ns u hu]), ?_⟩
    change ⟪u, -(R • u)⟫ ≤ 1
    rw [inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
    linarith
  have bad : ⟪u, a - -(R • u)⟫ ≤ 1 := (hc _ endPt).2
  rw [za, zero_sub, neg_neg, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at bad
  linarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
private theorem box_unit {A : Set E} {C : Set F}
    (hA : closedBall 0 1 ⊆ A) (hC : closedBall 0 1 ⊆ C) :
    closedBall (0 : Pair E F) 1 ⊆ box A C := by
  intro x hx
  have n : ‖x‖ ≤ 1 := by simpa [mem_closedBall] using hx
  refine ⟨hA ?_, hC ?_⟩ <;> rw [mem_closedBall, dist_zero_right]
  · exact (WithLp.norm_fst_le E x).trans n
  · exact (WithLp.norm_snd_le E x).trans n

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem box_body {A : Set E} {C : Set F} (hA : Body A) (hC : Body C)
    (hin : closedBall 0 1 ⊆ box A C) : Body (box A C) := by
  refine ⟨?_, ?_, interior_of_unit hin⟩
  · exact (hA.convex.prod hC.convex).linear_preimage (WithLp.linearEquiv 2 ℝ (E × F)).toLinearMap
  · exact (WithLp.homeomorphProd 2 E F).isCompact_preimage.mpr (hA.compact.prod hC.compact)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem flip_body {K : Set (Pair E F)} (h : Body K) (hin : closedBall 0 1 ⊆ K) :
    Body (flip ⁻¹' K) := by
  refine ⟨h.convex.linear_preimage flip.toLinearEquiv.toLinearMap,
    flip.toHomeomorph.isCompact_preimage.mpr h.compact, interior_of_unit ?_⟩
  intro x hx
  apply hin
  simpa [mem_closedBall] using hx

/-- Both ways of matching the two products would force central symmetry
in one of the factors, even if the translation mixes the two coordinates. -/
theorem ambiguous_cut_product {u v : E} {w z : F}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    (hw : ‖w‖ = 1) (hz : ‖z‖ = 1) (hwz : ⟪w, z⟫ = 0)
    {R : ℝ} (hR : 1 < R) : Ambiguous (box (cut u R) (cut w R)) := by
  have ha := cut_unit hu hR
  have hc := cut_unit hw hR
  have hin := box_unit ha hc
  have body := box_body (cut_body hu hR) (cut_body hw hR) hin
  refine ⟨body, _, flip_body body hin, covariogram_flip body, ?_⟩
  rintro (⟨a, ha'⟩ | ⟨a, ha'⟩)
  · apply cut_no_centre hw hz hwz hR (-a.snd)
    intro x hx
    have := ((ha' (WithLp.toLp 2 (0, x))).mp ⟨ha (mem_closedBall_self zero_le_one), hx⟩).2
    simpa [sub_eq_add_neg, add_comm] using this
  · apply cut_no_centre hu hv huv hR a.fst
    intro x hx
    exact ((ha' (WithLp.toLp 2 (x, 0))).mp ⟨hx, hc (mem_closedBall_self zero_le_one)⟩).1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem cut_product_bounds {u v : E} {w z : F}
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (hz : ‖z‖ = 1) (hwz : ⟪w, z⟫ = 0)
    {R : ℝ} (hR : 1 < R) :
    let K := box (cut u R) (cut w R)
    K ⊆ closedBall 0 (Real.sqrt 2 * R) ∧ diam K = 2 * (Real.sqrt 2 * R) := by
  let K := box (cut u R) (cut w R)
  have h0 : 0 < R := zero_lt_one.trans hR
  have hsq : (Real.sqrt 2 * R) ^ 2 = R ^ 2 + R ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have outer : K ⊆ closedBall 0 (Real.sqrt 2 * R) := by
    intro y hy
    have h1 : ‖y.fst‖ ≤ R := by simpa [mem_closedBall] using hy.1.1
    have h2 : ‖y.snd‖ ≤ R := by simpa [mem_closedBall] using hy.2.1
    rw [mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
      WithLp.prod_norm_sq_eq_of_L2, hsq]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 _) (pow_le_pow_left₀ (norm_nonneg _) h2 _)
  let a : Pair E F := WithLp.toLp 2 (R • v, R • z)
  have na : ‖a‖ = Real.sqrt 2 * R := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, hsq]
    simp [a, norm_smul, hv, hz, Real.norm_of_nonneg h0.le]
  have ap : a ∈ K := by
    simp [K, box, a, cut, mem_closedBall, norm_smul, Real.norm_of_nonneg h0.le,
      hv, hz, real_inner_smul_right, huv, hwz]
  have am : -a ∈ K := by
    simp [K, box, a, cut, mem_closedBall, norm_smul, Real.norm_of_nonneg h0.le,
      hv, hz, real_inner_smul_right, huv, hwz]
  refine ⟨outer, le_antisymm ?_ ?_⟩
  · apply diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    have x0 := mem_closedBall.mp (outer hx)
    have y0 := mem_closedBall.mp (outer hy)
    linarith [dist_triangle_right x y (0 : Pair E F)]
  · have hd := dist_le_diam_of_mem (isBounded_closedBall.subset outer) ap am
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ a, norm_smul, Real.norm_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 2), na] at hd
    exact hd

omit [FiniteDimensional ℝ E] in
private theorem shifted_ball {u : E} (hu : ‖u‖ = 1) {R : ℝ} (hR : 1 < R) :
    closedBall ((-((R - 1)/2)) • u) ((R + 1)/2) ⊆ cut u R := by
  intro x hx
  let a := (R - 1)/2
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have bound : ‖x - (-a) • u‖ ≤ (R+1)/2 := by
    simpa [mem_closedBall, dist_eq_norm, a] using hx
  constructor
  · rw [mem_closedBall, dist_zero_right]
    have ht := dist_triangle x ((-a) • u) 0
    rw [dist_zero_right, dist_zero_right, dist_eq_norm] at ht
    simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ha, hu, mul_one] at ht
    dsimp [a] at *
    linarith
  · change ⟪u, x⟫ ≤ 1
    have le := real_inner_le_norm u (x - (-a) • u)
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at le
    dsimp [a] at *
    linarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem product_inradius [Nontrivial (Pair E F)] {u : E} {w : F} {R : ℝ}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hR : 1 < R)
    (h : Body (box (cut u R) (cut w R))) :
    inradius (box (cut u R) (cut w R)) = (R + 1)/2 := by
  let K := box (cut u R) (cut w R)
  let r := inradius K
  obtain ⟨hr, c, hc⟩ := h.inball
  let e : Pair E F := WithLp.toLp 2 (u, 0)
  have he : ‖e‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [e, hu]
  apply le_antisymm
  · have nr : ‖r • e‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, he, mul_one]
    have plus : c + r • e ∈ K := hc (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, nr])
    have minus : c - r • e ∈ K := hc (by
      rw [mem_closedBall, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, nr])
    have ph : ⟪u, c.fst + r • u⟫ ≤ 1 := plus.1.2
    have mh : ‖c.fst - r • u‖ ≤ R := by
      simpa [mem_closedBall, e] using minus.1.1
    have low := real_inner_le_norm (-u) (c.fst - r • u)
    rw [inner_neg_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, hu] at low
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at ph
    change r ≤ (R + 1)/2
    linarith only [ph, mh, low]
  · let a := -((R - 1)/2)
    let y : Pair E F := WithLp.toLp 2 (a • u, a • w)
    apply h.le_inradius (c := y) (by linarith)
    intro x hx
    have d := mem_closedBall.mp hx
    exact ⟨shifted_ball hu hR (mem_closedBall.mpr ((WithLp.dist_fst_le x y).trans d)),
      shifted_ball hw hR (mem_closedBall.mpr ((WithLp.dist_snd_le x y).trans d))⟩

abbrev Factor (d : ℕ) := EuclideanSpace ℝ (Fin (d + 2))
abbrev Model (d : ℕ) := Pair (Factor 0) (Factor d)

private theorem axes (d : ℕ) :
    ∃ u v : Factor d, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 := by
  let i : Fin (d + 2) := ⟨0, by omega⟩
  let j : Fin (d + 2) := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  refine ⟨EuclideanSpace.single i 1, EuclideanSpace.single j 1, ?_, ?_, ?_⟩
  all_goals simp [EuclideanSpace.inner_single_left, hij]

theorem model_dimension (d : ℕ) : Module.finrank ℝ (Model d) = d + 4 := by
  rw [(WithLp.linearEquiv 2 ℝ (Factor 0 × Factor d)).finrank_eq, Module.finrank_prod]
  simp [Factor, finrank_euclideanSpace]
  omega

/-- Sharpness, with no geometric or analytic hypotheses left over.
The body is in a Euclidean space of dimension d+4, contains the unit
ball, lies in the concentric ball of radius c and has diameter 2c. -/
theorem sharpness (d : ℕ) {c : ℝ} (hc : Real.sqrt 2 < c) :
    ∃ K : Set (Model d), Ambiguous K ∧ closedBall 0 1 ⊆ K ∧
      K ⊆ closedBall 0 c ∧ diam K = 2 * c ∧ inradius K = (c / Real.sqrt 2 + 1) / 2 := by
  obtain ⟨u, v, hu, hv, huv⟩ := axes 0
  obtain ⟨w, z, hw, hz, hwz⟩ := axes d
  let R := c / Real.sqrt 2
  have hp : 0 < Real.sqrt 2 := by positivity
  have hR : 1 < R := (one_lt_div hp).mpr hc
  have e : Real.sqrt 2 * R = c := mul_div_cancel₀ _ hp.ne'
  refine ⟨_, ambiguous_cut_product hu hv huv hw hz hwz hR,
    box_unit (cut_unit hu hR) (cut_unit hw hR), ?_⟩
  have b := cut_product_bounds hv huv hz hwz hR
  rw [e] at b
  exact ⟨b.1, b.2, product_inradius hu hw hR (ambiguous_cut_product hu hv huv hw hz hwz hR).1⟩

end Products
end Matheron
