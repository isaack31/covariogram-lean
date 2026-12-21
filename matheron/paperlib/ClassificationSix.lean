import RayFrontier
import PolygonRaysComplete

/-! Classification of nontrivial covariogram ambiguities in dimension six. -/
noncomputable section
namespace Matheron

/-- Two six-dimensional convex bodies have the same covariogram and
are inequivalent exactly when, in common linear coordinates and up to
independent translations, they are products of two non-centrally
symmetric bodies with one factor reflected. -/
theorem classification_six {K L : Set (EuclideanSpace ℝ (Fin 6))} (hK : Body K) (hL : Body L) :
    (covariogram K = covariogram L ∧ ¬ Equivalent K L) ↔ SixProducts K L :=
  classification_six_of_polygon_rays hK hL DoubleTilt.polygon_ray_test

end Matheron
