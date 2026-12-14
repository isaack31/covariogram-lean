import Reduction
import Laplace
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.TietzeExtension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology NNReal BoundedContinuousFunction
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K L : Set E}
/-! Compactness of the normalized potentials. The functions live on E
so their derivatives are ordinary Fréchet derivatives. Compactness and
the integral limits only use their restrictions to the unit sphere. -/

structure PotentialFamily (K : Set E) (c : E) (φ : ℕ → C(E, ℝ)) : Prop where
  gradients : ∃ D : ℕ → E → E, (∀ n x, D n x ∈ K) ∧
    ∀ n x, HasFDerivAt (φ n) (innerSL ℝ (D n x - c)) x
  zero : ∀ n, φ n 0 = 0

variable {c : E} {φ : ℕ → C(E, ℝ)}

omit [FiniteDimensional ℝ E] in
theorem PotentialFamily.lipschitz (h : PotentialFamily K c φ) (hK : Body K) :
    ∃ R : ℝ≥0, ∀ n, LipschitzWith R (φ n) := by
  obtain ⟨D, inside, deriv⟩ := h.gradients
  obtain ⟨r, hr⟩ := hK.compact.exists_bound_of_continuousOn
    (continuous_id.sub (continuous_const (y := c))).continuousOn
  let R := Real.toNNReal r
  have bound (n : ℕ) (u v : E) : φ n u - φ n v ≤ (R : ℝ) * dist u v := by
    have line := segment_bound hK (φ n) (D n) (inside n) (deriv n) u (-v)
    rw [neg_neg, ← sub_eq_add_neg] at line
    obtain ⟨x, hx, ex, _⟩ := hK.max_support c (u-v)
    change φ n u - φ n v ≤ supportValue K c (u-v) at line
    rw [ex] at line
    rw [dist_eq_norm, mul_comm]
    have cs := norm_inner_le_norm (𝕜 := ℝ) (u-v) (x-c)
    rw [Real.norm_eq_abs] at cs
    exact line.trans ((le_abs_self _).trans (cs.trans
      (mul_le_mul_of_nonneg_left ((hr x hx).trans (Real.le_coe_toNNReal r)) (norm_nonneg _))))
  refine ⟨R, fun n => lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro u v
  rw [Real.dist_eq]
  have rev := bound n v u
  rw [dist_comm] at rev
  exact abs_le.mpr ⟨by linarith, bound n u v⟩

omit [FiniteDimensional ℝ E] in
private theorem PotentialFamily.sphere_bound (h : PotentialFamily K c φ)
    {R : ℝ≥0} (lip : ∀ n, LipschitzWith R (φ n)) (n : ℕ) (u : E) (hu : ‖u‖ = 1) :
    ‖φ n u‖ ≤ (R : ℝ) := by
  simpa only [h.zero, dist_zero_right, hu, mul_one] using (lip n).dist_le_mul u 0

/-- Arzelà–Ascoli on the sphere and a continuous extension of the limit. -/
theorem PotentialFamily.subsequence (h : PotentialFamily K c φ) (hK : Body K) :
    ∃ (a : C(E, ℝ)) (k : ℕ → ℕ), StrictMono k ∧
      ∀ u, ‖u‖ = 1 → Tendsto (fun n => φ (k n) u) atTop (𝓝 (a u)) := by
  let S := sphere (0 : E) 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let F : ℕ → S →ᵇ ℝ := fun n => BoundedContinuousFunction.mkOfCompact ((φ n).restrict S)
  let A := range F
  obtain ⟨R, lip⟩ := h.lipschitz hK
  have eqct : Equicontinuous (fun f : A => (f.val : S → ℝ)) := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ R
    rintro ⟨f, n, rfl⟩
    exact lipschitzWith_iff_dist_le_mul.mpr fun x y => (lip n).dist_le_mul x.val y.val
  have comp : IsCompact (closure A) := by
    apply BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℝ) R)
      (isCompact_closedBall _ _) A _ eqct
    rintro f x ⟨n, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    exact h.sphere_bound lip n x (by simp [S])
  obtain ⟨a, _, k, mono, conv⟩ := comp.tendsto_subseq
    (x := F) (fun n => subset_closure (mem_range_self n))
  obtain ⟨g, hg⟩ := a.toContinuousMap.exists_restrict_eq (show IsClosed S from isClosed_sphere)
  refine ⟨g, k, mono, ?_⟩
  intro u hu
  let x : S := ⟨u, by simp [S, hu]⟩
  have val : g u = a x := congrArg (fun f : C(S, ℝ) => f x) hg
  rw [val]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp conv ε hε] with n hn
  exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist
    (f := F (k n)) (g := a) x) hn

variable [MeasurableSpace E] [BorelSpace E]

/-- Pointwise convergence suffices to pass every continuous spherical
test to the limit along the same subsequence. -/
theorem PotentialFamily.integrals (h : PotentialFamily K c φ) (hK : Body K)
    {a : C(E, ℝ)} {k : ℕ → ℕ}
    (conv : ∀ u, ‖u‖ = 1 → Tendsto (fun n => φ (k n) u) atTop (𝓝 (a u)))
    (μ : Measure E) [IsFiniteMeasure μ] (ψ : C(E, ℝ)) :
    Tendsto (fun n => areaTest μ (ψ * φ (k n))) atTop (𝓝 (areaTest μ (ψ * a))) := by
  obtain ⟨R, lip⟩ := h.lipschitz hK
  obtain ⟨B, hb⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    ψ.continuous.continuousOn
  have ae := ae_restrict_mem (μ := μ) (isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet
  apply tendsto_integral_of_dominated_convergence
    (μ := μ.restrict (sphere (0 : E) 1)) (F := fun n => ⇑(ψ * φ (k n))) (f := ⇑(ψ * a))
    (fun _ => B * R) (fun n => (ψ * φ (k n)).continuous.aestronglyMeasurable)
    (integrable_const _)
  · intro n
    filter_upwards [ae] with u hu
    rw [ContinuousMap.mul_apply, norm_mul]
    exact mul_le_mul (hb u hu) (h.sphere_bound lip (k n) u (by simpa [mem_sphere] using hu))
      (norm_nonneg _) ((norm_nonneg _).trans (hb u hu))
  · filter_upwards [ae] with u hu
    exact (conv u (by simpa [mem_sphere] using hu)).const_mul (ψ u)

end Matheron
