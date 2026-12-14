import Contact
import Mathlib.Analysis.Convex.Topology
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}

/-- A difference of two interior points gives an overlap with positive volume. -/
theorem covariogram_pos {x y : E} (hx : x ∈ interior K) (hy : y ∈ interior K) :
    0 < covariogram K (x - y) := by
  let U := interior K ∩ (fun z => z - (x - y)) ⁻¹' interior K
  have op : IsOpen U := isOpen_interior.inter
    (isOpen_interior.preimage (continuous_id.sub continuous_const))
  have ne : U.Nonempty := ⟨x, hx, by simpa using hy⟩
  have sub : U ⊆ overlap K (x - y) := by
    intro z hz
    exact ⟨interior_subset hz.1, interior_subset hz.2⟩
  exact (op.measure_pos volume ne).trans_le (measure_mono sub)

private theorem width_le (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (c d u : E) :
    supportValue K c u + supportValue K c (-u) ≤
    supportValue L d u + supportValue L d (-u) := by
  let b := supportValue L d u + supportValue L d (-u)
  let H := {z : E × E | ⟪u, z.1 - z.2⟫ ≤ b}
  have closed : IsClosed H := isClosed_le
    (continuous_const.inner (continuous_fst.sub continuous_snd)) continuous_const
  have sub : interior K ×ˢ interior K ⊆ H := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have pos := covariogram_pos hx hy
    rw [eq] at pos
    obtain ⟨z, hz, hz'⟩ := nonempty_of_measure_ne_zero
      (show volume (overlap L (x-y)) ≠ 0 from pos.ne')
    have pos1 := hL.le_support d u hz
    have pos2 := hL.le_support d (-u) hz'
    change ⟪u, x-y⟫ ≤ supportValue L d u + supportValue L d (-u)
    simp only [inner_neg_left, inner_sub_right] at pos1 pos2 ⊢
    linarith
  have all := closure_minimal sub closed
  rw [closure_prod_eq, hK.convex.closure_interior_eq_closure_of_nonempty_interior hK.full,
    hK.compact.isClosed.closure_eq] at all
  obtain ⟨x, hx, ex, _⟩ := hK.max_support c u
  obtain ⟨y, hy, ey, _⟩ := hK.max_support c (-u)
  have bd : ⟪u, x-y⟫ ≤ supportValue L d u + supportValue L d (-u) :=
    all (show (x,y) ∈ K ×ˢ K from ⟨hx, hy⟩)
  simp only [inner_neg_left, inner_sub_right] at ex ey bd
  linarith

/-- Equal covariograms imply equal widths at every vector. Independent origins
are allowed. This deduction uses neither normals nor Fourier analysis. -/
theorem widths_of_covariogram (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (c d u : E) :
    hK.support c u + hK.support c (-u) = hL.support d u + hL.support d (-u) :=
  le_antisymm (width_le hK hL eq c d u) (width_le hL hK eq.symm d c u)

end Matheron
