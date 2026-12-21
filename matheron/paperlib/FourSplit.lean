import PlanarFiniteness
import CommonCurve

/-! At the sum of two common shapes, the first Fourier radius gives
the required common curve. The test only uses four of its values. -/
open Set MeasureTheory Module Matheron.Contact Matheron.Liu Matheron.FourRays
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))
variable {K L P Q : Set E} {W : Submodule ℝ E} {σ : E →ₗ[ℝ] W}
    {e : Frame} {R : Set Y} {f g : V → ℂ} {p q : E}

theorem split_of_two_minima (hK : Body K) (fact : Factorization K L f g) (sum : K = P+Q)
    (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    (same : W = commonPlane P Q) (dim : finrank ℝ W = 2) (ret : ∀ z : W, σ z = z)
    (ef : UniformExpansion (recentered f p) {i | ∀ z ∈ directions Q, i z = 0})
    (eg : UniformExpansion (recentered g q) {i | ∀ z ∈ directions P, i z = 0})
    {e' : Frame} (pa : ∀ z, (e z).1 = 0 ↔ z ∈ directions P)
    (pb : ∀ z, (e' z).1 = 0 ↔ z ∈ directions Q)
    {S : Set Y} (kr : IsCompact R) (nr : R.Nonempty) (ks : IsCompact S) (ns : S.Nonempty)
    (ga : PairedMinimum (e '' Q) R) (gb : PairedMinimum (e' '' P) S) :
    let D := frameFibre e' σ '' S + frameFibre e σ '' R
    Body D → -D = D → ¬ FourHull D → Splits (K-K) := by
  intro D body sym bad
  obtain ⟨μ,_,_,test⟩ := first_curve_directions body sym bad dim
  have profiles := planar_profiles body sym bad μ
  have area : 0 < volume.real D :=
    ENNReal.toReal_pos ((isOpen_interior.measure_pos volume body.full).trans_le
      (measure_mono interior_subset)).ne' body.compact.measure_lt_top.ne
  exact split_of_minimum_curve hK fact sum kp vp kq vq dp dq same dim ret ef eg
    pa pb kr nr ks ns ga gb (radial_analytic μ (profiles.analytic body)) area test.sign profiles.zero

theorem split_of_two_shapes (hK : Body K) (fact : Factorization K L f g) (sum : K = P+Q)
    (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    (same : W = commonPlane P Q) (dim : finrank ℝ W = 2) (ret : ∀ z : W, σ z = z)
    (ef : UniformExpansion (recentered f p) {i | ∀ z ∈ directions Q, i z = 0})
    (eg : UniformExpansion (recentered g q) {i | ∀ z ∈ directions P, i z = 0})
    {e' : Frame} (pa : ∀ z, (e z).1 = 0 ↔ z ∈ directions P)
    (pb : ∀ z, (e' z).1 = 0 ↔ z ∈ directions Q)
    {S : Set Y} (kr : IsCompact R) (nr : R.Nonempty) (ks : IsCompact S) (ns : S.Nonempty)
    (ga : GenericCopies (e '' Q) R) (gb : GenericCopies (e' '' P) S) :
    let D := frameFibre e' σ '' S + frameFibre e σ '' R
    Body D → -D = D → ¬ FourHull D → Splits (K-K) := by
  exact split_of_two_minima hK fact sum kp vp kq vq dp dq same dim ret ef eg
    pa pb kr nr ks ns (ga.paired (kq.image e.continuous)) (gb.paired (kp.image e'.continuous))

end Matheron.Boundary
