import StripDensity

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal Pointwise
noncomputable section
namespace Matheron.Surface
open Tails
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
local notation "P" => V × ℝ
local notation "Z" => ↥S × ℝ


namespace LayerSpace
variable (A : LayerSpace n)

abbrev Samples := Fin n × Bool → Lp ℝ 2 A.law

structure Control (C : ℝ) (u : A.Samples) : Prop where
  pos : ∀ i, 0 ≤ u i
  norm : ∀ i, ‖u i‖ ≤ C
  bound : ∀ i T, 0 ≤ T → (∫ p in A.project ⁻¹' slice T, u i p ∂A.law) ≤ C*T

def exitMoment (u : A.Samples) (i : Fin n) (v : V) :=
  (2 * ∫ p in A.project ⁻¹' window v, u (i,true) p ∂A.law) -
  (2 * ∫ p in A.project ⁻¹' window v, u (i,false) p ∂A.law)

def smoothMoment (u : A.Samples) (b : Cutoff) (ψ : C(V,ℝ)) :=
  ∑ i, ((2 * ∫ p, (layerTest b ψ i ∘ A.project) p * u (i,true) p ∂A.law) -
    (2 * ∫ p, (layerTest b ψ i ∘ A.project) p * u (i,false) p ∂A.law))

def Weak (u : ℕ → A.Samples) (g : A.Samples) : Prop :=
  ∀ i, ∀ φ : Z → ℝ, MemLp φ 2 A.law →
    Tendsto (fun k => ∫ p, φ p * u k i p ∂A.law) atTop (𝓝 (∫ p, φ p * g i p ∂A.law))

variable {A} {u : ℕ → A.Samples} {g : A.Samples}

theorem Weak.restrict (h : A.Weak u g) (i) {s : Set Z} (hs : MeasurableSet s)
    (fin : A.law s ≠ ∞) :
    Tendsto (fun k => ∫ p in s, u k i p ∂A.law) atTop (𝓝 (∫ p in s, g i p ∂A.law)) := by
  have hh := h i _ (memLp_indicator_const 2 hs.nullMeasurableSet (1:ℝ) (Or.inr fin))
  have eq (f : Lp ℝ 2 A.law) :
      (∫ p, s.indicator (fun _ => (1:ℝ)) p * f p ∂A.law) = ∫ p in s, f p ∂A.law := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ s <;> simp [hp]
  simp_rw [eq] at hh
  exact hh

theorem Weak.exitMoment (h : A.Weak u g) (i : Fin n) (v : V) :
    Tendsto (fun k => A.exitMoment (u k) i v) atTop (𝓝 (A.exitMoment g i v)) := by
  have ms : MeasurableSet (window v) := measurableSet_lt (by fun_prop) (by fun_prop)
  exact ((h.restrict (i,true) (A.meas ms) (A.finite_window v)).const_mul 2).sub
    ((h.restrict (i,false) (A.meas ms) (A.finite_window v)).const_mul 2)

theorem Weak.smoothMoment (h : A.Weak u g) (b : Cutoff) (hb : b.rOut < 1 / 2)
    (ψ : C(V,ℝ)) :
    Tendsto (fun k => A.smoothMoment (u k) b ψ) atTop (𝓝 (A.smoothMoment g b ψ)) := by
  unfold LayerSpace.smoothMoment
  refine tendsto_finsetSum _ (fun i _ => ?_)
  exact ((h (i,true) _ (A.tests i b hb ψ)).const_mul 2).sub
    ((h (i,false) _ (A.tests i b hb ψ)).const_mul 2)

/-- The single extraction handles the continuum of exit directions and
all smooth tests. No convergence or limit measure is part of Control. -/
theorem extract {C : ℝ} (hc : 0 ≤ C) (h : ∀ k, A.Control C (u k)) :
    ∃ (j : ℕ → ℕ) (g : A.Samples) (M : LayerTrace n), StrictMono j ∧ A.Weak (u ∘ j) g ∧
      (∀ i v, flux M i v = A.exitMoment g i v) ∧
      ∀ b ψ, Antisymmetric ψ → M.eval b ψ = A.smoothMoment g b ψ := by
  obtain ⟨j,f,hj,hf⟩ := weak_finite u (fun k => (h k).pos) (fun k => (h k).norm)
  have w : A.Weak (u ∘ j) f := fun i => (hf i).2
  have valid (i) : Strip (A.paired (f i)) := by
    apply A.paired_strip (hf i).1 hc
    intro T ht
    have ms : MeasurableSet (slice (n := n) T) := measurableSet_lt measurable_snd measurable_const
    exact le_of_tendsto (w.restrict i (A.meas ms) (A.finite T ht))
      (.of_forall fun k => (h (j k)).bound i T ht)
  let M : LayerTrace n := ⟨fun i => A.paired (f (i,true)),fun i => A.paired (f (i,false)),
    fun i => valid (i,true),fun i => valid (i,false)⟩
  refine ⟨j,f,M,hj,w,fun i v => ?_,fun b ψ odd => ?_⟩
  · exact congrArg₂ (· - ·) (A.window_moment (hf (i,true)).1 v)
      (A.window_moment (hf (i,false)).1 v)
  · apply Finset.sum_congr rfl
    intro i _
    have ev (p : P) : layerTest b ψ i (mirror p) = layerTest b ψ i p := by
      simp [layerTest,mirror,odd p.1]
    have ints := all_layer_tests M b ψ i
    exact congrArg₂ (· - ·) (A.paired_test (hf (i,true)).1 ev ints.1)
      (A.paired_test (hf (i,false)).1 ev ints.2)

end LayerSpace

end Matheron.Surface
