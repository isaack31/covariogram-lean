import Mathlib.MeasureTheory.Function.LpOrder
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.Topology.Algebra.Module.WeakSpace

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
open TauCeti
variable {α : Type} [MeasurableSpace α] {μ : Measure α}

theorem weak_closed {u : ℕ → Lp ℝ 2 μ} {s : Set (Lp ℝ 2 μ)}
    (hs : IsClosed s) (cv : Convex ℝ s) (bd : Bornology.IsBounded s) (mem : ∀ k, u k ∈ s) :
    ∃ (j : ℕ → ℕ) (g : Lp ℝ 2 μ), StrictMono j ∧ g ∈ s ∧
      ∀ φ : α → ℝ, MemLp φ 2 μ →
      Tendsto (fun k => ∫ x, φ x * u (j k) x ∂μ) atTop (𝓝 (∫ x, φ x * g x ∂μ)) := by
  have sur : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 2 μ)) :=
    Lp.surjective_inclusionInDoubleDual (by norm_num) (by norm_num)
  have cl : IsCompact (toWeakSpace ℝ (Lp ℝ 2 μ) '' s) :=
    isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded sur
      hs cv bd
  have mem (k) : toWeakSpace ℝ _ (u k) ∈ toWeakSpace ℝ (Lp ℝ 2 μ) '' s :=
    ⟨_,mem k,rfl⟩
  obtain ⟨_,⟨g,hg,rfl⟩,j,hj,h⟩ := isSeqCompact_toWeakSpace_of_isCompact cl mem
  refine ⟨j,g,hj,hg,fun φ hp => ?_⟩
  have eq (w : Lp ℝ 2 μ) : innerSL ℝ (hp.toLp φ) w = ∫ x, φ x * w x ∂μ := by
    rw [innerSL_apply_apply, real_inner_comm, L2.inner_toLp]
    simp only [Real.inner_apply, mul_comm]
  have ht := tendsto_toWeakSpace_iff_forall_eval_tendsto.mp h (innerSL ℝ (hp.toLp φ))
  simp_rw [eq] at ht
  exact ht

theorem weak_field {u : ℕ → Lp ℝ 2 μ} {B : ℝ} (bd : ∀ k, ‖u k‖ ≤ B) :
    ∃ (j : ℕ → ℕ) (g : Lp ℝ 2 μ), StrictMono j ∧
      ∀ φ : α → ℝ, MemLp φ 2 μ →
      Tendsto (fun k => ∫ x, φ x * u (j k) x ∂μ) atTop (𝓝 (∫ x, φ x * g x ∂μ)) := by
  let s := closedBall (0 : Lp ℝ 2 μ) B
  obtain ⟨j,g,hj,_,he⟩ := weak_closed (u := u) (s := s) isClosed_closedBall
    (convex_closedBall _ _) isBounded_closedBall (fun k => by simpa [s] using bd k)
  exact ⟨j,g,hj,he⟩

end Matheron
