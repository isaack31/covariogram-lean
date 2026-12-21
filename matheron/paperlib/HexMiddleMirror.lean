import HexMiddleOrder
import HexFree

/-! The area transform satisfies the mirror conditions in every
positive disk of the affine hexagon. -/
open Set Matheron.Liu
open scoped Pointwise
noncomputable section
namespace Matheron.DoubleTilt.Turn
local notation "X" => EuclideanSpace ℝ (Fin 2)

private theorem moment_mirror {j : ℕ} (pj : 0 < j) {H : ℂ → ℂ → ℂ}
    (diff : Differentiable ℂ (Function.uncurry H))
    (free : ∀ b : ℝ, b ∈ Icc (-1:ℝ) 1 → ∀ z ∈ Metric.sphere (0:ℂ) Real.pi, H b z ≠ 0)
    {c : ℂ} (nc : c ≠ 0) (val : ∀ b z, H b z = c * hexMoment b (hexLevel j+z)) :
    Mirror H j := by
  have radial : Differentiable ℂ (H 0) :=
    diff.comp (show Differentiable ℂ (fun z : ℂ => ((0:ℂ),z)) by fun_prop)
  have angular : Differentiable ℂ (fun b => H b 0) :=
    diff.comp (show Differentiable ℂ (fun b : ℂ => (b,(0:ℂ))) by fun_prop)
  obtain ⟨odd,middle,dbl⟩ := hex_radial pj radial nc (val 0)
  refine ⟨diff,?_,free,odd,middle,dbl,?_⟩
  · intro b z
    rw [val,val,hexMoment_even]
  intro ev
  exact hex_angular pj ev angular nc (fun b => by rw [val,add_zero])

theorem SideFrame.mirror {S : Set X} {e : X ≃L[ℝ] (ℝ × ℝ)} {u v : X}
    (f : SideFrame S e u v) (body : Body S) (sym : -S = S) (shape : e '' S = hex)
    (j : ℕ) (pj : 0 < j) : Mirror (layer u v (exponentialTransform S) j) j := by
  obtain ⟨c,nc,formula⟩ := f.hex_transform body shape
  exact moment_mirror pj (layer_diff u v j (transform_entire body))
    (f.free body sym shape j pj) nc (fun b z => formula b (hexLevel j+z))

end Matheron.DoubleTilt.Turn
