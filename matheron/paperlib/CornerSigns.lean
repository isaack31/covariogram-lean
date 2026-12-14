import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic

open Filter
open scoped Topology
namespace Matheron.Corner

/-- At a zero of a rational factor in the reciprocal tilt coordinate,
the first-order terms cancel between opposite vertices. The other
factor only has to converge to the same value at the two ends. -/
theorem paired_limit {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    {f : ℝ → ℂ} {d b : ℂ} {g h : ι → ℂ}
    (hr : Tendsto r l (𝓝[≠] 0)) (hf : HasDerivAt f d 0) (hz : f 0 = 0)
    (hg : Tendsto g l (𝓝 b)) (hh : Tendsto h l (𝓝 b)) :
    Tendsto (fun i => (r i)⁻¹ • (f (r i) * g i + f (-r i) * h i)) l (𝓝 0) := by
  have hn : Tendsto (fun i => -r i) l (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_iff.mp hr).1.neg
    · simpa using (tendsto_nhdsWithin_iff.mp hr).2
  have hs : Tendsto (fun t : ℝ => t⁻¹ • f t) (𝓝[≠] 0) (𝓝 d) := by
    have e : slope f 0 = fun t => t⁻¹ • f t := by
      funext t
      simp [slope_def_module, hz]
    rw [← e]
    exact hasDerivAt_iff_tendsto_slope.mp hf
  have e := ((hs.comp hr).mul hg).sub ((hs.comp hn).mul hh)
  simpa [Function.comp_def, smul_add, mul_assoc] using e

/-- The paired limit rules out any real linear test with a uniform
strict sign after scaling. This includes finite sums of frequencies. -/
theorem excludes_test {ι : Type*} {l : Filter ι} [l.NeBot]
    {κ : Type*} {s : Finset κ} {z : κ → ι → ℂ} {c : ℝ}
    (hz : ∀ k ∈ s, Tendsto (z k) l (𝓝 0))
    (p : κ → ℂ →L[ℝ] ℝ) (hc : 0 < c)
    (ht : ∀ᶠ i in l, c ≤ ∑ k ∈ s, p k (z k i)) : False := by
  have lim : Tendsto (fun i => ∑ k ∈ s, p k (z k i)) l (𝓝 0) := by
    simpa using tendsto_finsetSum s
      (fun k hk => (p k).continuous.continuousAt.tendsto.comp (hz k hk))
  exact hc.not_ge (ge_of_tendsto lim ht)

end Matheron.Corner
