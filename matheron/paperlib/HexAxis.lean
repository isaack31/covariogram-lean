import PolygonSide
import TurnBranches

open Set Metric MeasureTheory Matheron.Liu
open scoped Pointwise RealInnerProductSpace Real
noncomputable section
namespace Matheron.DoubleTilt.Turn
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "V" => (X →L[ℝ] ℂ)

def sectorAxis (u v : X) (b t : ℂ) : V :=
  coord u v 0 ((1+b)*t/4) ((3-b)*t/4)

def layer (u v : X) (F : V → ℂ) (j : ℕ) (b z : ℂ) : ℂ :=
  F (sectorAxis u v b (2*j*π+z))

structure Mirror (H : ℂ → ℂ → ℂ) (j : ℕ) : Prop where
  analytic : Differentiable ℂ (Function.uncurry H)
  even : ∀ b z, H (-b) z = H b z
  free : ∀ b : ℝ, b ∈ Icc (-1:ℝ) 1 → ∀ z ∈ sphere (0:ℂ) π, H b z ≠ 0
  odd : Odd j → ∀ z ∈ ball (0:ℂ) π, H 0 z = 0 → deriv (H 0) z ≠ 0
  middle : Even j → ∀ z ∈ ball (0:ℂ) π, H 0 z = 0 → z = 0
  double : Even j → deriv (H 0) 0 = 0
  order : Even j → analyticOrderNatAt (fun b => H b 0) 0 = 2

end Matheron.DoubleTilt.Turn
