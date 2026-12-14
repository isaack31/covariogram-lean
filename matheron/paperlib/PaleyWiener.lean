import PWSupport
import PWInversion

open MeasureTheory Set Metric Filter
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
namespace Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => E →L[ℝ] ℂ

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- L² Paley–Wiener inversion in a finite-dimensional real inner product
space. One common compact container works for all multiplicative constants.
The radius from the Gaussian estimate is deliberately non-optimal. -/
theorem paleyWiener : PaleyWiener E := by
  intro R r T hT
  let d := (Module.finrank ℝ E : ℝ) + 1
  have hd : (Module.finrank ℝ E : ℝ) < d := by unfold d; linarith
  obtain ⟨B,hB⟩ := hT.isBounded.subset_closedBall (0 : E)
  let S := max B (price E R + d + 1)
  have ps : 0 < S := by
    have a : 0 ≤ price E R := by unfold price; positivity
    have p := (Nat.cast_nonneg _).trans hd.le
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have C : Body (closedBall (0:E) S) := by
    refine ⟨convex_closedBall _ _, isCompact_closedBall _ _, (0:E), ?_⟩
    exact mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ ps)
  refine ⟨_, C, hB.trans (closedBall_subset_closedBall (le_max_left _ _)), ?_⟩
  rintro F hf ⟨M,m,b⟩ herm sq
  have c := continuousOn_univ.mp hf.continuousOn
  have p : Continuous (fun ξ : E => point ξ 0) := by unfold point; fun_prop
  refine compact_of_damp (c.comp p) sq (fun ξ => coords_hermitian herm ξ 0) C
    (fun _ ht => damp_integrable hf m r b hd ht) ?_
  intro x hx
  have far : S < ‖x‖ := by simpa using hx
  exact inverse_damp_far hf m r b hd x ((le_max_right _ _).trans far.le)

end Matheron.Liu
