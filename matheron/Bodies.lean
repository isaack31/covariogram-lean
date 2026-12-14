import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Convex.Body
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron

/-! We work in a finite-dimensional real inner product space with its Borel
σ-algebra and canonical Lebesgue volume. The interior condition excludes
lower-dimensional sets, whose ambient covariogram would vanish identically. -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Body (K : Set E) : Prop where
  convex : Convex ℝ K
  compact : IsCompact K
  full : (interior K).Nonempty

def overlap (K : Set E) (x : E) : Set E := {y | y ∈ K ∧ y - x ∈ K}

theorem Body.closedOverlap {K : Set E} (h : Body K) (x : E) : IsClosed (overlap K x) :=
  h.compact.isClosed.inter (h.compact.isClosed.preimage (continuous_id.sub continuous_const))

/-- The two allowed ambiguities. A single vector must work for the whole body. -/
def Equivalent (K L : Set E) : Prop :=
  (∃ a : E, ∀ x : E, x ∈ K ↔ x + a ∈ L) ∨ (∃ a : E, ∀ x : E, x ∈ K ↔ a - x ∈ L)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def covariogram (K : Set E) (x : E) : ENNReal := volume (overlap K x)

@[simp] theorem covariogram_zero (K : Set E) : covariogram K 0 = volume K := by
  simp [covariogram, overlap]

def Ambiguous (K : Set E) : Prop :=
  Body K ∧ ∃ L : Set E, Body L ∧ covariogram K = covariogram L ∧ ¬ Equivalent K L

end Matheron
