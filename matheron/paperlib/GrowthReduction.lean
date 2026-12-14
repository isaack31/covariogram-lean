import Criterion
import JointGrowth

open Filter Set Metric MeasureTheory
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron
variable {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "W" => (V →L[ℝ] ℂ)

/-- A limit for the normalized real log of a specified entire factor. -/
def Liu.AxisGrowth (α : W → ℂ) (k : ℕ → ℕ) (a : C(V,ℝ)) : Prop :=
  ∃ A : C(V,ℝ), (∀ x, α (Liu.axis x) = ↑(Real.exp (A x))) ∧ GrowthLimit k A a

namespace Surface
open ConvexBody

/-- No condition on the diameter, growth rates or normal directions.
The odd tests use the same subsequence as the two real logarithms. -/
theorem joint_growth (hn : 1 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L)
    {α β : W → ℂ} (h : Liu.Factorization K L α β) :
    ∃ (k : ℕ → ℕ) (a b : C(V,ℝ)), StrictMono k ∧
      Liu.AxisGrowth α k a ∧ Liu.AxisGrowth β k b ∧
      RatePair hK hL (surface (body hK)) (surface (body hL)) a b := by
  obtain ⟨F,ha,hb⟩ := physical_fields_for_factors hK hL h
  have pair := F.pair.shifts hK hL
  obtain ⟨k,a,b,hk,x,y⟩ := pair.growth hK hL
  obtain ⟨hl,hr⟩ := F.estimates hn hK hL
  obtain ⟨s,t⟩ := F.smooth_tests hn hK hL hl hr
  have ev := evenTests_of_covariogram hK hL eq
  have sk := s.exitTests hK (F.second.field_mem hL hK F.first F.weight.symm
    F.pair.smoothA (smooth_reflect F.pair.smoothB)) (derivativeField_spec _ _) ev
  have sl := t.exitTests hL (F.first.field_mem hK hL F.second F.weight
    F.pair.smoothA F.pair.smoothB) (derivativeField_spec _ _) (fun f hf => (ev f hf).symm)
  exact ⟨k,a,b,hk,⟨F.A,ha,x⟩,⟨F.B,hb,y⟩,
    pair.ratePair hK hL sk sl (Scales.grid_escapes.comp hk) x.conv y.conv⟩

end Surface

end Matheron
