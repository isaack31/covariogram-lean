import Even
import Boundary
import Assembly
import Layers
import LiuInverses
import NormalComparison

open MeasureTheory Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron.Surface
variable {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}
local notation "V" => EuclideanSpace ℝ (Fin n)

/-- An unconditional case. Only K is assumed centrally symmetric.
The partner L is arbitrary, and no diameter restriction is imposed. -/
theorem translate_of_centrally_symmetric (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (c : V)
    (symm : ∀ x, x ∈ K ↔ c + c - x ∈ K) :
    ∃ a : V, ∀ x, x ∈ K ↔ x + a ∈ L := by
  have one (u : V) : hK.support c (-u) ≤ hK.support c u := by
    obtain ⟨x, hx, ex, _⟩ := hK.max_support c (-u)
    have h := hK.le_support c u ((symm x).mp hx)
    rw [show c + c - x - c = -(x - c) by abel, inner_neg_right] at h
    rw [inner_neg_left] at ex
    exact ex.trans_le h
  have ev := evenTests_of_covariogram hK hL eq (hK.support c) (by
    intro u _
    exact le_antisymm (one u) (by simpa only [neg_neg] using one (-u)))
  have good : Equivalent K L := by
    by_contra bad
    have vol : volume K = volume L := by simpa using congrFun eq 0
    exact (strictTests hn hK hL vol bad c).1.ne ev
  rcases good with tr | ⟨b, hb⟩
  · exact tr
  · refine ⟨b - (c+c), fun x => ?_⟩
    rw [symm x, hb, show b - (c+c-x) = x + (b-(c+c)) by abel]

/-- Diameter criterion with the remaining assumptions on uncentred,
smooth radial tests and the shifted families. The even part of the area
measure and the strict comparisons are proved from geometric inputs. -/
theorem uniqueness_of_inputs (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L)
    (data : BoundaryInputs hK hL (surface (body hK)) (surface (body hL)))
    (bound : diam K ≤ 2 * Real.sqrt 2 * inradius K) : Equivalent K L :=
  uniqueness_of_factors hn hK hL eq
    (factors_of_inputs hK hL (evenTests_of_covariogram hK hL eq) data) bound

/-- The Fourier version exposes the surviving assumptions separately.
Both tests use the derivatives of the very same log factors. -/
theorem uniqueness_of_fourier (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L)
    {A B : C(V, ℝ)} (pair : FourierPair K L A B)
    (left : SmoothTests hK (surface (body hK)) (surface (body hL))
      (derivativeField (A - reflect B) (smooth_diff pair.smoothA (smooth_reflect pair.smoothB))))
    (right : SmoothTests hL (surface (body hL)) (surface (body hK))
      (derivativeField (A - B) (smooth_diff pair.smoothA pair.smoothB)))
    (bound : diam K ≤ 2 * Real.sqrt 2 * inradius K) : Equivalent K L :=
  uniqueness_of_inputs hn hK hL eq ⟨A, B, pair.shifts hK hL, left, right⟩ bound

/-- The factor data use only real frequencies on an auxiliary body C.
The remaining boundary input supplies two subsequential layer models
and the exit identities on windows, for the same logarithms. -/
theorem uniqueness_of_layers (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L)
    {C : Set V} (hC : Body C) {α β : V → V → ℂ} (f : CompactFactors K L C α β)
    (layers : ∀ (A B : C(V,ℝ)), (∀ x, A x = Real.log (α 0 x).re) →
      (∀ x, B x = Real.log (β 0 x).re) →
      ∀ (a : ContDiff ℝ 1 A) (b : ContDiff ℝ 1 B),
      LayerLimits hK (surface (body hK)) (surface (body hL))
        (derivativeField (A - reflect B) (smooth_diff a (smooth_reflect b))) ∧
      LayerLimits hL (surface (body hL)) (surface (body hK))
        (derivativeField (A - B) (smooth_diff a b)))
    (bound : diam K ≤ 2 * Real.sqrt 2 * inradius K) : Equivalent K L := by
  obtain ⟨A,B,pair,ea,eb⟩ := f.assemble hK hL hC
  obtain ⟨left,right⟩ := layers A B ea eb pair.smoothA pair.smoothB
  exact uniqueness_of_fourier hn hK hL eq pair left.smooth right.smooth bound

/-- Diameter criterion starting before factorization. The hypotheses
on the canonical products, L² inversion and boundary layers are separate.
No family of shifted inverse transforms is an input to this theorem. -/
theorem uniqueness_of_canonical (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L)
    {D J : (V →L[ℝ] ℂ) → ℂ} (h : Liu.Coherent K L D J) (pw : Liu.PaleyWiener V)
    (layers : ∀ (A B : C(V,ℝ)),
      (∀ x, A x = Real.log (Liu.alpha K L D (Liu.axis x)).re) →
      (∀ x, B x = Real.log (Liu.beta K L J (Liu.axis x)).re) →
      ∀ (a : ContDiff ℝ 1 A) (b : ContDiff ℝ 1 B),
      LayerLimits hK (surface (body hK)) (surface (body hL))
        (derivativeField (A - reflect B) (smooth_diff a (smooth_reflect b))) ∧
      LayerLimits hL (surface (body hL)) (surface (body hK))
        (derivativeField (A - B) (smooth_diff a b)))
    (bound : diam K ≤ 2 * Real.sqrt 2 * inradius K) : Equivalent K L := by
  obtain ⟨C,hC,pair⟩ := (h.factorization hK hL eq).compact hK hL pw
  refine uniqueness_of_layers hn hK hL eq hC pair ?_ bound
  intro A B a b
  simp only [Liu.coords, Liu.point_zero] at a b
  exact layers A B a b

/-- It suffices to supply homogeneous Taylor coefficients on generic lines
and bounds on the real subspace. The global functions are constructed. -/
theorem uniqueness_of_coefficients (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L)
    {p q : FormalMultilinearSeries ℂ (V →L[ℝ] ℂ) ℂ}
    (h : Liu.Interpolates K L p q) (pw : Liu.PaleyWiener V)
    (layers : ∀ (A B : C(V,ℝ)),
      (∀ x, A x = Real.log (Liu.alpha K L (Liu.assemble p) (Liu.axis x)).re) →
      (∀ x, B x = Real.log (Liu.beta K L (Liu.assemble q) (Liu.axis x)).re) →
      ∀ (a : ContDiff ℝ 1 A) (b : ContDiff ℝ 1 B),
      LayerLimits hK (surface (body hK)) (surface (body hL))
        (derivativeField (A - reflect B) (smooth_diff a (smooth_reflect b))) ∧
      LayerLimits hL (surface (body hL)) (surface (body hK))
        (derivativeField (A - B) (smooth_diff a b)))
    (bound : diam K ≤ 2 * Real.sqrt 2 * inradius K) : Equivalent K L :=
  uniqueness_of_canonical hn hK hL eq (h.coherent hK) pw layers bound

/-- The two trace identities for the logarithms of any interpolating series. -/
def InterpolantLimits (hK : Body K) (hL : Body L) : Prop :=
  ∀ (p q : FormalMultilinearSeries ℂ (V →L[ℝ] ℂ) ℂ),
    Liu.Interpolates K L p q → ∀ (A B : C(V,ℝ)),
    (∀ x, A x = Real.log (Liu.alpha K L (Liu.assemble p) (Liu.axis x)).re) →
    (∀ x, B x = Real.log (Liu.beta K L (Liu.assemble q) (Liu.axis x)).re) →
    ∀ (a : ContDiff ℝ 1 A) (b : ContDiff ℝ 1 B),
    LayerLimits hK (surface (body hK)) (surface (body hL))
      (derivativeField (A - reflect B) (smooth_diff a (smooth_reflect b))) ∧
    LayerLimits hL (surface (body hL)) (surface (body hK))
      (derivativeField (A - B) (smooth_diff a b))

/-- No estimates or families of global transforms are supplied. The
boundary assertion is required for the interpolants of the canonical
products, for which the analytic argument provides the coefficients. -/
theorem uniqueness_of_regular_moments (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L)
    (h : Liu.RegularMoments K L) (pw : Liu.PaleyWiener V)
    (layers : InterpolantLimits hK hL)
    (bound : diam K ≤ 2 * Real.sqrt 2 * inradius K) : Equivalent K L := by
  obtain ⟨p,q,jets⟩ := (h.polynomials hK hL).interpolate hK hL eq
  exact uniqueness_of_coefficients hn hK hL eq jets pw (layers p q jets) bound

/-- Local polynomial data for the common zeros suffice. The real and
complex generic sets and the regularity of all moments are consequences. -/
theorem uniqueness_of_local_models (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L)
    (h : Liu.LocalCommonModels K L) (pw : Liu.PaleyWiener V)
    (layers : InterpolantLimits hK hL)
    (bound : diam K ≤ 2 * Real.sqrt 2 * inradius K) : Equivalent K L := by
  exact uniqueness_of_regular_moments hn hK hL eq (h.glue.regular hK hL) pw layers bound

/-- The factorization and the requisite power sums are now constructed
from the two bodies. Compact inversion and the boundary limits are separate. -/
theorem uniqueness_of_inversion_and_layers (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L)
    (pw : Liu.PaleyWiener V)
    (layers : InterpolantLimits hK hL)
    (bound : diam K ≤ 2 * Real.sqrt 2 * inradius K) : Equivalent K L := by
  exact uniqueness_of_local_models hn hK hL eq (Liu.local_common_models hK hL) pw layers bound

/-- The factorization and the L² inversion theorem have no extra inputs.
This statement keeps the interface with subsequential traces. -/
theorem uniqueness_of_layer_limits (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L)
    (layers : InterpolantLimits hK hL)
    (bound : diam K ≤ 2 * Real.sqrt 2 * inradius K) : Equivalent K L :=
  uniqueness_of_inversion_and_layers hn hK hL eq Liu.paleyWiener layers bound

/-- Convert the two comparisons for the same pair of fields into smooth
tests for exactly the factors from which those fields were constructed. -/
theorem PhysicalPair.smooth_tests (F : PhysicalPair K L) (h : 1 ≤ n)
    (hK : Body K) (hL : Body L) (hl : BoundaryEstimates hK F.left)
    (hr : BoundaryEstimates hL F.right) :
    SmoothTests hK (surface (body hK)) (surface (body hL))
      (derivativeField (F.A - reflect F.B)
        (smooth_diff F.pair.smoothA (smooth_reflect F.pair.smoothB))) ∧
    SmoothTests hL (surface (body hL)) (surface (body hK))
      (derivativeField (F.A - F.B) (smooth_diff F.pair.smoothA F.pair.smoothB)) := by
  obtain ⟨A⟩ := boundary_frame h hK
  obtain ⟨B⟩ := boundary_frame h hL
  obtain ⟨l,r⟩ := F.control hK hL
  constructor
  · exact (hr.layers h r (F.second.field_mem hL hK F.first F.weight.symm F.pair.smoothA
      (smooth_reflect F.pair.smoothB)) A fun R i v => (F.windows h A R i v).2).smooth
  · exact (hl.layers h l (F.first.field_mem hK hL F.second F.weight F.pair.smoothA
      F.pair.smoothB) B fun R i v => (F.windows h R B i v).1).smooth

theorem PhysicalPair.boundary_inputs (F : PhysicalPair K L) (h : 1 ≤ n)
    (hK : Body K) (hL : Body L) (hl : BoundaryEstimates hK F.left)
    (hr : BoundaryEstimates hL F.right) :
    BoundaryInputs hK hL (surface (body hK)) (surface (body hL)) :=
  ⟨F.A,F.B,F.pair.shifts hK hL,F.smooth_tests h hK hL hl hr⟩

/-- The area measures are fixed for both orders and all choices of centres. -/
theorem analyticBridge (hn : 2 ≤ n) (hK : Body K) (hL : Body L) : AnalyticBridge hK hL := by
  intro eq
  have h : 1 ≤ n := by omega
  obtain ⟨F⟩ := physical_fields_of_covariogram hK hL eq
  obtain ⟨hl,hr⟩ := F.estimates h hK hL
  exact ⟨surface (body hK), surface (body hL), inferInstance, inferInstance,
    strictTests hn hK hL, moments_of_factors hK hL
      (factors_of_inputs hK hL (evenTests_of_covariogram hK hL eq)
        (F.boundary_inputs h hK hL hl hr))⟩

/-- A variant for alternative proofs of the two comparison estimates. -/
theorem uniqueness_of_boundary_estimates (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L)
    (est : ∀ F : PhysicalPair K L, BoundaryEstimates hK F.left ∧ BoundaryEstimates hL F.right)
    (bound : diam K ≤ 2 * Real.sqrt 2 * inradius K) : Equivalent K L := by
  obtain ⟨F⟩ := physical_fields_of_covariogram hK hL eq
  obtain ⟨hl,hr⟩ := est F
  exact uniqueness_of_inputs hn hK hL eq (F.boundary_inputs (by omega) hK hL hl hr) bound

/-- Covariogram rigidity at the sharp diameter-to-inradius threshold. -/
theorem uniqueness (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L)
    (bound : diam K ≤ 2 * Real.sqrt 2 * inradius K) : Equivalent K L := by
  have : NeZero n := ⟨by omega⟩
  exact uniqueness_of_bridge hK hL (analyticBridge hn hK hL) eq bound

end Matheron.Surface
