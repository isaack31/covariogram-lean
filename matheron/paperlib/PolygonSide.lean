import PhaseTail
import PolygonChord

/-! A chart sends the selected pair of opposite sides to the two
horizontal segments of the unit square. -/
open Set MeasureTheory Matheron.Liu Matheron.FourRays
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt.Turn
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "P" => ℝ × ℝ

def hex : Set P := {z | |z.2| ≤ 1 ∧ |z.1| + |z.2| ≤ 2}

structure SideFrame (S : Set X) (e : X ≃L[ℝ] P) (u v : X) : Prop where
  first : ∀ z, (e z).1 = ⟪u,z⟫
  second : ∀ z, (e z).2 = ⟪v,z⟫
  one : supportValue S 0 v = 1
  bound : ∀ z ∈ e '' S, |z.2| ≤ 1
  top : ∀ x : ℝ, (x,1) ∈ e '' S ↔ |x| ≤ 1

def SingularPhases (S : Set X) (u v : X) : Prop :=
  ∀ w z : ℝ, exponentialTransform S (coord u v 0 w z) = 0 →
    fderiv ℂ (exponentialTransform S) (coord u v 0 w z) = 0 →
    (w/Real.pi) • u + (z/Real.pi) • v ∈ vertexPhases (S.extremePoints ℝ)

end Matheron.DoubleTilt.Turn
