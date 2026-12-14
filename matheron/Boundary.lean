import Shifts
import Radial

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}

variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The outstanding analytic assertions on the real axis. The *same*
factorization must give the shifted Plancherel data and both families
of smooth boundary limits. Tests at translated centres are not inputs. -/
def BoundaryInputs (hK : Body K) (hL : Body L) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : Prop :=
  ∃ (A B : C(E, ℝ)) (h : ShiftPair K L A B),
    SmoothTests hK μ ν (derivativeField (A - reflect B)
      (smooth_diff h.smoothA (smooth_reflect h.smoothB))) ∧
    SmoothTests hL ν μ (derivativeField (A - B) (smooth_diff h.smoothA h.smoothB))

/-- The two log potentials, their ranges, the common correction, and
the integrals for the full radial weight follow from these data. -/
theorem factors_of_inputs (hK : Body K) (hL : Body L)
    (ev : EvenTests μ ν) (data : BoundaryInputs hK hL μ ν) : FactorData hK hL μ ν := by
  obtain ⟨A, B, h, k, l⟩ := data
  obtain ⟨χ, even, ek, el⟩ := h.common hK hL
  obtain ⟨gk, gl⟩ := h.gradients hK hL
  obtain ⟨p, q, first, second, w⟩ := h.shifts
  refine ⟨A - reflect B, A - B, χ, even, ek, el, gk, gl, ?_, ?_⟩
  · exact k.exitTests hK (second.field_mem hL hK first w.symm h.smoothA
      (smooth_reflect h.smoothB)) (derivativeField_spec _ _) ev
  · exact l.exitTests hL (first.field_mem hK hL second w h.smoothA h.smoothB)
      (derivativeField_spec _ _) (fun f hf => (ev f hf).symm)

end Matheron
