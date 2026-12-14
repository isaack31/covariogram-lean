import Criterion
import Threshold

open MeasureTheory Set Metric
noncomputable section
namespace Matheron

section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) {K L : Set E}

private theorem pull_equivalence (f : E ≃ₗ[ℝ] F) (h : Equivalent (f '' K) (f '' L)) :
    Equivalent K L := by
  rcases h with ⟨a,ha⟩ | ⟨a,ha⟩
  · left
    exact ⟨f.symm a, fun x => by simpa [f.image_eq_preimage_symm] using ha (f x)⟩
  · right
    exact ⟨f.symm a, fun x => by simpa [f.image_eq_preimage_symm] using ha (f x)⟩

theorem Body.isometric_image (hK : Body K) : Body (e '' K) := by
  refine ⟨hK.convex.linear_image e.toLinearEquiv.toLinearMap, hK.compact.image e.continuous, ?_⟩
  exact e.toHomeomorph.image_interior K ▸ hK.full.image e.toHomeomorph

theorem inradius_isometric_image (K : Set E) : inradius (e '' K) = inradius K := by
  unfold inradius
  rw [← image_compl_eq e.bijective,image_image]
  simp only [Metric.infDist_image e.isometry]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [MeasurableSpace F] [BorelSpace E] [BorelSpace F]

theorem covariogram_isometric_image (hK : Body K) (x : F) :
    covariogram (e '' K) x = covariogram K (e.symm x) := by
  have h : overlap (e '' K) x = e.symm ⁻¹' overlap K (e.symm x) := by
    ext y
    simp only [overlap,e.image_eq_preimage_symm,mem_ofPred_eq,mem_preimage,map_sub]
  rw [covariogram,h,e.symm.measurePreserving.measure_preimage
    (hK.closedOverlap _).measurableSet.nullMeasurableSet]
  rfl

theorem Ambiguous.isometric_image (h : Ambiguous K) : Ambiguous (e '' K) := by
  obtain ⟨hK,L,hL,eq,bad⟩ := h
  refine ⟨hK.isometric_image e,e '' L,hL.isometric_image e,?_,?_⟩
  · funext x
    rw [covariogram_isometric_image e hK,covariogram_isometric_image e hL,eq]
  · exact fun h => bad (pull_equivalence e.toLinearEquiv h)

/-- All ratios of ambiguous bodies in the given Euclidean space. -/
def ambiguityRatios (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Set ℝ :=
  {x | ∃ K : Set E, Ambiguous K ∧ x = diam K / inradius K}

theorem ambiguityRatios_congr (e : E ≃ₗᵢ[ℝ] F) : ambiguityRatios E = ambiguityRatios F := by
  apply Subset.antisymm
  · rintro x ⟨K,hK,rfl⟩
    exact ⟨e '' K,hK.isometric_image e, by rw [e.diam_image,inradius_isometric_image]⟩
  · rintro x ⟨K,hK,rfl⟩
    exact ⟨e.symm '' K,hK.isometric_image e.symm, by rw [e.symm.diam_image,inradius_isometric_image]⟩

end

open Products
attribute [local instance] pairMeas pairBorel

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)

/-- The strict inequality in Theorem 1 of the paper. -/
theorem Ambiguous.diameter_gt (hn : 2 ≤ n) {K : Set V} (h : Ambiguous K) :
    2 * Real.sqrt 2 * inradius K < diam K := by
  obtain ⟨hK,L,hL,eq,bad⟩ := h
  exact lt_of_not_ge fun le => bad (Surface.uniqueness hn hK hL eq le)

theorem product_ratios (d : ℕ) :
    ratios d = ambiguityRatios (EuclideanSpace ℝ (Fin (d+4))) :=
  ambiguityRatios_congr ((stdOrthonormalBasis ℝ (Model d)).reindex
    (finCongr (model_dimension d))).repr

/-- The lower bound, its optimality in every dimension at least four,
and exclusion of the endpoint, all for the same set of ratios. -/
theorem sharp_infimum (hn : 4 ≤ n) :
    IsGLB (ambiguityRatios V) (2 * Real.sqrt 2) ∧
      2 * Real.sqrt 2 ∉ ambiguityRatios V := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have glb := sharp_infimum_of_lower (n-4)
  rw [product_ratios,Nat.sub_add_cancel hn] at glb
  apply glb
  rintro x ⟨K,hK,rfl⟩
  exact (lt_div_iff₀ hK.1.inball.1).mpr (hK.diameter_gt (by omega))

theorem Products.sharp_infimum (d : ℕ) :
    IsGLB (ratios d) (2 * Real.sqrt 2) ∧ 2 * Real.sqrt 2 ∉ ratios d := by
  rw [product_ratios]
  exact Matheron.sharp_infimum (by omega)

section

variable {K L : Set (EuclideanSpace ℝ (Fin n))}

private theorem body_image (e : V ≃ₗ[ℝ] V) (hK : Body K) : Body (e '' K) := by
  let f := e.toContinuousLinearEquiv.toHomeomorph
  refine ⟨hK.convex.linear_image e.toLinearMap,hK.compact.image f.continuous,?_⟩
  exact f.image_interior K ▸ hK.full.image f

private theorem overlap_image (e : V ≃ₗ[ℝ] V) (K : Set V) (x : V) :
    covariogram (e '' K) x = ENNReal.ofReal |LinearMap.det e.toLinearMap| *
      covariogram K (e.symm x) := by
  have h : overlap (e '' K) x = e '' overlap K (e.symm x) := by
    ext y
    simp only [overlap,e.image_eq_preimage_symm,mem_ofPred_eq,mem_preimage,map_sub]
  rw [covariogram,h]
  exact volume.addHaar_image_linearMap e.toLinearMap _

/-- It suffices that some invertible change of coordinates puts the
first body within the diameter bound. -/
theorem uniqueness_of_affine_position (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (e : V ≃ₗ[ℝ] V)
    (bound : diam (e '' K) ≤ 2 * Real.sqrt 2 * inradius (e '' K)) : Equivalent K L := by
  have same : covariogram (e '' K) = covariogram (e '' L) := by
    funext x
    rw [overlap_image,overlap_image,eq]
  exact pull_equivalence e (Surface.uniqueness hn (body_image e hK) (body_image e hL) same bound)

/-- In (1.1) an invertible linear map sends the ellipsoids to balls.
Their centres may differ. -/
theorem uniqueness_of_ellipsoid_bounds (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (e : V ≃ₗ[ℝ] V) (a b : V)
    (lower : closedBall a 1 ⊆ e '' K) (upper : e '' K ⊆ closedBall b (Real.sqrt 2)) :
    Equivalent K L := by
  have : NeZero n := ⟨by omega⟩
  apply uniqueness_of_affine_position hn hK hL eq e
  have r := (body_image e hK).le_inradius zero_le_one lower
  exact (diam_mono upper isBounded_closedBall).trans
    ((diam_closedBall (Real.sqrt_nonneg _)).trans (le_mul_of_one_le_right (by positivity) r))

end

end Matheron
