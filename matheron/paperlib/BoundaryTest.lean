import BoundaryLayers

open Set Module MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆} {p : E₆ →ₗ[ℝ] Plane}
    {T : Set ↥(directions P ⊓ directions Q : Submodule ℝ E₆)} {c : ℝ}

/-- The weighted test, expressed as an upper bound on the right
derivative of the volume above the constant layer. -/
theorem product_of_variation (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (sum : K = P+Q) (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (d : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 2)
    (base : Body (p '' P)) (asym : ¬ HasCentre (p '' P))
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty) (sym : -T = T)
    (hc : 0 < c) (lo : ∀ x ∈ P, c ≤ area P T x) {b : ℝ}
    (der : HasDerivWithinAt (excess P p T c) b (Ioi 0) 0) (hb : b ≤ 0) : ProductPair K L := by
  apply productPair_of_uniform hK hL eq bad sum k v dq
  refine uniform_of_gain_zero k v base asym d kt vt nt hc lo ?_
  obtain ⟨_,x,hx,_⟩ := base.full.mono interior_subset
  exact gain_zero_of_variation (J := level P p (area P T)) (c := c)
    (fun s => (compact_superlevel k kt s).image p.continuous_of_finiteDimensional)
    (fun s => (convex_superlevel k v d kt vt nt s).linear_image p)
    der hb (layer_comparison k ⟨x,hx⟩ kt vt sym p c)

/-- Constant boundary areas, allowing a null exceptional set. The
first variation identity is a separate hypothesis. It is the remaining
link to the area measures for the specific mean thickening. -/
theorem product_of_boundary (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (sum : K = P+Q) (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (d : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 2)
    (ker : LinearMap.ker p = directions Q)
    (base : Body (p '' P)) (asym : ¬ HasCentre (p '' P))
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty) (sym : -T = T)
    {μ : Measure Plane} (support : frontier (p '' P) ⊆ μ.support)
    {F w : Plane → ℝ} (trace : ∀ᵐ y ∂μ, ∃ x ∈ P, p x = y ∧ F y = area P T x)
    (hc : 0 < c) (same : ∀ᵐ y ∂μ, F y = c)
    (wall : HasDerivWithinAt (excess P p T c) (∫ y, w y * (F y - c) ∂μ) (Ioi 0) 0) :
    ProductPair K L := by
  refine product_of_variation hK hL eq bad sum k v dq d base asym kt vt nt sym hc ?_ wall ?_
  · refine lower_of_boundary k v (by rw [ker]) d kt vt nt support ?_
    filter_upwards [trace,same] with y hy ey
    obtain ⟨x,hx,e,f⟩ := hy
    exact ⟨x,hx,e,(ey.symm.trans f).le⟩
  · have e : (fun y => w y * (F y - c)) =ᵐ[μ] fun _ => 0 := by
      filter_upwards [same] with y hy
      simp [hy]
    rw [integral_congr_ae e,integral_zero]

end Matheron.Boundary
