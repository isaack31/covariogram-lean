import ZeroCluster
import TraceEstimate
import HarmonicLift

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open Complex InnerProductSpace
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Every bounded portion is described locally by finitely many monic
polynomials. Equality against all tests supported in the disc expresses
equality of counting measures, including multiplicities. Clusters may
extend outside the disc. -/
def LocalClusters (m : W → ℂ → ℕ) : Prop :=
  ∀ x : W, ∀ R : ℝ, 0 < R → ∃ (l : ℕ) (n : Fin l → ℕ) (C : ∀ i, Cluster x (n i)),
    ∀ᶠ y in 𝓝 x, ∀ φ : ℂ → ℝ, (∀ a, R < ‖a‖ → φ a = 0) →
      ∑' a : ℂ, (m y a : ℝ) * φ a = ∑ i, ∑ j, φ ((C i).root y j)

variable {m : W → ℂ → ℕ} {b : ℂ} {k : ℕ} {T : ℝ}

theorem LocalClusters.test (loc : LocalClusters m) (hk : 2 ≤ k) (hb : ‖b‖ = 1)
    (ht : 1 ≤ T) (x : W) :
    let u : W → ℝ := fun y => traceCut (m y) k b T
    ContinuousAt u x ∧ ∃ f : W → ℂ, AnalyticAt ℂ f x ∧ u x = (f x).re ∧
      ∀ᶠ y in 𝓝 x, (f y).re ≤ u y := by
  intro u
  have t : 0 < T := by linarith
  have hd : 0 < level k T := by unfold level; positivity
  obtain ⟨l,n,C,eq⟩ := loc x (T^2) (by positivity)
  have e : u =ᶠ[𝓝 x] fun y => ∑ i, (C i).trace k b (level k T) y :=
    eq.mono fun _ hy => hy (fun a => cutoff b (level k T) (weight k a))
      (fun a ha => (weight_tail hk ht ha hb).1)
  constructor
  · apply ContinuousAt.congr _ e.symm
    exact tendsto_finsetSum _ fun i _ => ((C i).continuous_trace hd).tendsto
  choose h a v low using fun i => (C i).lower_test k hb hd
  refine ⟨fun y => ∑ i, h i y, Finset.analyticAt_fun_sum _ (fun i _ => a i), ?_, ?_⟩
  · rw [e.eq_of_nhds, re_sum]
    exact Finset.sum_congr rfl fun i _ => v i
  filter_upwards [e, eventually_all.mpr low] with y ey ly
  rw [ey, re_sum]
  exact Finset.sum_le_sum fun i _ => ly i

theorem LocalClusters.subharmonic [CompleteSpace W] (loc : LocalClusters m) (hk : 2 ≤ k) (hb : ‖b‖ = 1)
    (ht : 1 ≤ T) {γ : ℂ → W} (hg : Differentiable ℂ γ) (s : Set ℂ) :
    SubharmonicOn (fun z => traceCut (m (γ z)) k b T) s := by
  refine subharmonic_of_support (continuous_iff_continuousAt.mpr fun z =>
    (loc.test hk hb ht (γ z)).1.comp (hg z).continuousAt) ?_ s
  intro z
  obtain ⟨h,a,e,lo⟩ := (loc.test hk hb ht (γ z)).2
  exact ⟨_, (a.comp (hg.analyticAt z)).harmonicAt_re, e, (hg z).continuousAt.eventually lo⟩

end Matheron.Liu
