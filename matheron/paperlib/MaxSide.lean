import MaxSideHex
import MaxSidePhases

/-! A polygonal side chosen before inspecting the zero set. -/
open Set Matheron.Liu Matheron.FourRays
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt.Turn

local notation "X" => EuclideanSpace ℝ (Fin 2)

theorem maximal_side {S : Set X} (body : Body S) (sym : -S = S) (finite : FiniteHull S)
    (bad : ¬ FourHull S) :
    ∃ (e : X ≃L[ℝ] (ℝ × ℝ)) (u v : X), SideFrame S e u v ∧
      (SingularPhases S u v → RegularColumns S u v ∨ e '' S = hex) := by
  obtain ⟨V,fin,hull⟩ := finite
  have ext : (S.extremePoints ℝ).Finite := fin.subset (by
    rw [hull]
    exact extremePoints_convexHull_subset (𝕜 := ℝ))
  have gen := (closure_convexHull_extremePoints body.compact body.convex).symm
  rw [(ext.isClosed_convexHull ℝ).closure_eq] at gen
  obtain ⟨p,q,ch⟩ := MaxSide.choose body sym ext gen
  obtain ⟨e,c⟩ := MaxSide.coordinates ch
  obtain ⟨u,v,f⟩ := c.frame body ext gen sym
  obtain ⟨r,hit⟩ := c.hit body ext gen sym bad
  refine ⟨e,u,v,f,?_⟩
  intro sing
  have up : ⟪u,p⟫ = 1 := by rw [← f.first,c.ep]
  have vp : ⟪v,p⟫ = 1 := by rw [← f.second,c.ep]
  have uq : ⟪u,q⟫ = -1 := by rw [← f.first,c.eq]
  have vq : ⟪v,q⟫ = 1 := by rw [← f.second,c.eq]
  rcases MaxSide.phase_cases sing ch.left ch.right hit.mem up vp uq vq
      (hit.wide.trans_eq (f.first r)) ((f.first r).symm.trans_lt hit.narrow) with reg|grid
  · exact .inl reg
  right
  apply hit.hexagon body gen sym f
  intro z hz
  rw [f.first,f.second]
  exact grid z hz

end Matheron.DoubleTilt.Turn
