import GridRates
import CountableProducts

/-! A sufficient condition for the local scale theorem using one
fixed transverse line through the common plane. -/
open Set MeasureTheory Filter Matheron.Liu
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

/-- The factor on the vertical line lies in a fixed finite span.
At a section of size λ the sum has size 1+λ, hence r=1/(1+λ).
Neither countability nor a repetition of sizes is assumed. -/
theorem HomotheticEnds.of_divisors {Q : Set E} {e : Frame} {W : Submodule ℝ E}
    {T : Set W} (sh : HomotheticEnds Q e T) (body : Body T) (ξ : W →L[ℝ] ℂ)
    {d : ℕ} (F : Fin d → ℂ → ℂ) (hol : ∀ i, Differentiable ℂ (F i))
    (rows : ∃ᶠ z in residual ℝ,
      let u := unit2 0 + z • unit2 1
      ∃ (r : ℝ) (a : Fin d → ℂ), (HasScale Q e T u r ∨ HasScale Q e T (-u) r) ∧
        GridDivisor (ray T ξ) (fun w => ∑ i, a i * F i w) r) :
    CountableScales Q e T := by
  have valid := ray_valid body ξ
  refine ⟨sh,_,countable_factorScales valid.entire
    (valid.at_zero.trans_ne one_ne_zero) F hol,?_⟩
  apply rows.mono
  intro z hz
  obtain ⟨r,a,scale,data⟩ := hz
  exact ⟨r,⟨scale.elim (fun h => h.1.1) (fun h => h.1.1),a,data⟩,scale⟩

end Matheron.Boundary
