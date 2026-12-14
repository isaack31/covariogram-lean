import Layers
import WeakField

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal Pointwise
noncomputable section
namespace Matheron.Surface
open Tails
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
local notation "P" => V × ℝ
variable {K : Set (EuclideanSpace ℝ (Fin n))}


variable {α : Type} [MeasurableSpace α] {μ : Measure α}

/-- Bounded nonnegative densities have a common subsequence for every
L² test, without any separability hypothesis on the collection of tests. -/
theorem weak_positive {u : ℕ → Lp ℝ 2 μ} {B : ℝ} (pos : ∀ k, 0 ≤ u k)
    (bd : ∀ k, ‖u k‖ ≤ B) :
    ∃ (j : ℕ → ℕ) (g : Lp ℝ 2 μ), StrictMono j ∧ 0 ≤ g ∧
      ∀ φ : α → ℝ, MemLp φ 2 μ →
      Tendsto (fun k => ∫ x, φ x * u (j k) x ∂μ) atTop (𝓝 (∫ x, φ x * g x ∂μ)) := by
  let s := Ici (0 : Lp ℝ 2 μ) ∩ closedBall 0 B
  have cv : Convex ℝ (Ici (0 : Lp ℝ 2 μ)) := by
    intro x hx y hy a b ha hb _
    have ha' := (Lp.coeFn_nonneg x).mpr hx
    have hb' := (Lp.coeFn_nonneg y).mpr hy
    refine (Lp.coeFn_nonneg _).mp ?_
    filter_upwards [Lp.coeFn_add (a • x) (b • y),Lp.coeFn_smul a x,Lp.coeFn_smul b y,
      ha',hb'] with z hz h₁ h₂ h₃ h₄
    rw [hz, Pi.add_apply, h₁, h₂, Pi.smul_apply, Pi.smul_apply]
    exact add_nonneg (mul_nonneg ha h₃) (mul_nonneg hb h₄)
  obtain ⟨j,g,hj,hg,he⟩ := weak_closed (u := u) (s := s)
    (isClosed_Ici.inter isClosed_closedBall) (cv.inter (convex_closedBall _ _))
    (isBounded_closedBall.subset inter_subset_right) (fun k => ⟨pos k,by simpa using bd k⟩)
  exact ⟨j,g,hj,hg.1,he⟩

theorem weak_finite {ι : Type} [Fintype ι] (u : ℕ → ι → Lp ℝ 2 μ) {B : ℝ}
    (pos : ∀ k i, 0 ≤ u k i) (bd : ∀ k i, ‖u k i‖ ≤ B) :
    ∃ (j : ℕ → ℕ) (g : ι → Lp ℝ 2 μ), StrictMono j ∧ ∀ i, 0 ≤ g i ∧
      ∀ φ : α → ℝ, MemLp φ 2 μ →
      Tendsto (fun k => ∫ x, φ x * u (j k) i x ∂μ) atTop (𝓝 (∫ x, φ x * g i x ∂μ)) := by
  classical
  suffices ∀ s : Finset ι, ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ i ∈ s,
      ∃ g : Lp ℝ 2 μ, 0 ≤ g ∧ ∀ φ : α → ℝ, MemLp φ 2 μ →
        Tendsto (fun k => ∫ x, φ x * u (j k) i x ∂μ) atTop (𝓝 (∫ x, φ x * g x ∂μ)) by
    obtain ⟨j,hj,t⟩ := this Finset.univ
    choose g hg using fun i => t i (Finset.mem_univ _)
    exact ⟨j,g,hj,hg⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨j,hj,h⟩ := ih
    obtain ⟨k,g,hk,p,conv⟩ := weak_positive (u := fun l => u (j l) i)
      (fun l => pos _ _) (fun l => bd _ _)
    refine ⟨j ∘ k,hj.comp hk,fun r hr => ?_⟩
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact ⟨g,p,conv⟩
    obtain ⟨f,hf,cv⟩ := h r hr
    exact ⟨f,hf,fun φ a => (cv φ a).comp hk.tendsto_atTop⟩

end Matheron.Surface
