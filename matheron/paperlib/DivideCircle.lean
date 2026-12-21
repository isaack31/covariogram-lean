import TiltZeros
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Division through a zero of a limiting factor. Use the same circle
at both ends. Pointwise convergence and a uniform bound on that circle
suffice, with no bound or limit assumed for the quotients. -/
open Filter Set Metric MeasureTheory Real
open scoped Topology
noncomputable section
namespace Matheron.Boundary
variable {w : ℂ} {r : ℝ} {F M : ℝ → ℂ → ℂ} {H : ℝ × ℂ → ℂ} {Z : ℂ → ℂ}

private theorem centre_limit {B : ℝ} (hr : 0 < r)
    (an : ∀ᶠ t in atTop, Differentiable ℂ (F t))
    (bd : ∀ᶠ t in atTop, ∀ z ∈ sphere w r, ‖F t z‖ ≤ B)
    (lim : ∀ z ∈ sphere w r, Tendsto (fun t => F t z) atTop (𝓝 (Z z))) :
    Tendsto (fun t => F t w) atTop (𝓝 (circleAverage Z w r)) := by
  let μ := volume.restrict (Ioc 0 (2*π))
  let p := circleMap w r
  have mem (θ : ℝ) : p θ ∈ sphere w r := circleMap_mem_sphere _ hr.le _
  have i : Integrable (fun _ : ℝ => B) μ := by unfold μ; exact integrable_const _
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := fun t θ => F t (p θ)) (f := fun θ => Z (p θ)) (fun _ => B)
    (an.mono fun t ht => (ht.continuous.comp (continuous_circleMap w r)).aestronglyMeasurable)
    (bd.mono fun t ht => Eventually.of_forall fun θ => ht _ (mem θ)) i
    (Eventually.of_forall fun θ => lim _ (mem θ))
  have avg : Tendsto (fun t => circleAverage (F t) w r) atTop (𝓝 (circleAverage Z w r)) := by
    simp only [circleAverage,intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact tendsto_const_nhds.smul h
  refine avg.congr' ?_
  filter_upwards [an] with t ht
  exact ht.diffContOnCl.circleAverage

theorem quotient_rim_bound {q : ℝ → ℝ} (lq : Tendsto q atTop (𝓝 0)) {b : ℝ} (pb : 0 < b)
    (good : ∀ᶠ p : ℝ in 𝓝 0, ∀ z ∈ sphere w r, b < ‖H (p,z)‖)
    (eq : ∀ᶠ t in atTop, ∀ z, M t z = H (q t,z) * F t z)
    (bd : ∃ B, ∀ z ∈ sphere w r, ∀ t, ‖M t z‖ ≤ B) :
    ∃ C, ∀ᶠ t in atTop, ∀ z ∈ sphere w r, ‖F t z‖ ≤ C := by
  obtain ⟨B,hB⟩ := bd
  refine ⟨B/b,?_⟩
  filter_upwards [lq.eventually good,eq] with t ht e z hz
  rw [le_div_iff₀ pb,mul_comm]
  have h := hB z hz t
  rw [e,norm_mul] at h
  exact (mul_le_mul_of_nonneg_right (ht z hz).le (norm_nonneg _)).trans h

theorem quotient_limit {q : ℝ → ℝ} (lq : Tendsto q atTop (𝓝 0))
    (c : Continuous H) (hr : 0 < r) {b : ℝ} (pb : 0 < b)
    (good : ∀ᶠ p : ℝ in 𝓝 0, ∀ z ∈ sphere w r, b < ‖H (p,z)‖)
    (an : ∀ᶠ t in atTop, Differentiable ℂ (F t))
    (eq : ∀ᶠ t in atTop, ∀ z, M t z = H (q t,z) * F t z)
    (bd : ∃ B, ∀ z ∈ sphere w r, ∀ t, ‖M t z‖ ≤ B)
    (lim : ∀ z, Tendsto (fun t => M t z) atTop (𝓝 (Z z))) :
    Tendsto (fun t => F t w) atTop (𝓝 (circleAverage (fun z => Z z / H (0,z)) w r)) := by
  have rim (z) (hz : z ∈ sphere w r) := norm_pos_iff.mp (pb.trans (good.self_of_nhds z hz))
  obtain ⟨C,bound⟩ := quotient_rim_bound lq pb good eq bd
  refine centre_limit hr an bound ?_
  intro z hz
  have den := (c.tendsto (0,z)).comp (lq.prodMk_nhds (tendsto_const_nhds (x := z)))
  refine ((lim z).div den (rim z hz)).congr' ?_
  filter_upwards [lq.eventually good,eq] with t ht e
  change M t z / H (q t,z) = _
  rw [e,mul_div_cancel_left₀ _ (norm_pos_iff.mp (pb.trans (ht z hz)))]

end Matheron.Boundary
