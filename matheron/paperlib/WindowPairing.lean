import WindowNorm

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


variable {hK : Body K}
namespace BoundaryFrame
variable (B : BoundaryFrame hK)

private theorem sq_pair {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ)^2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  have eq {p q : α → ℝ} (hp : MemLp p 2 μ) (hq : MemLp q 2 μ) :
      (∫ x, p x * q x ∂μ) = ⟪hp.toLp p,hq.toLp q⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp,hq.coeFn_toLp] with x hx hy
    rw [Real.inner_apply,hx,hy]
  simp only [pow_two,eq hf hg,eq hf hf,eq hg hg,real_inner_self_eq_norm_sq]
  simpa only [← pow_two,mul_pow,sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)) 2

/-- Pair the moving windows with any family satisfying the local strip
energy bound. Neither a fixed representative nor pointwise convergence
of the family is required. -/
theorem window_pairing {b : S → V} (m : Measurable b)
    (hb : ∀ᵐ u ∂B.law, ⟪B.dir u,b u⟫ = 1) (v : V) (R : ℝ)
    (Y : ℝ → S × ℝ → ℝ) {C : ℝ}
    (bd : ∀ᶠ t : ℝ in 𝓝[>] 0, MemLp (Y t) 2 (B.law.prod (volume.restrict (Ioo 0 R))) ∧
      (∫ z, Y t z ^ 2 ∂B.law.prod (volume.restrict (Ioo 0 R))) ≤ C) :
    Tendsto (fun t => ∫ z, B.discrepancy b v t z * Y t z
      ∂B.law.prod (volume.restrict (Ioo 0 R))) (𝓝[>] 0) (𝓝 0) := by
  let μ := B.law.prod (volume.restrict (Ioo 0 R))
  have z := ((B.window_L2 m hb v R).mul_const C).sqrt
  rw [zero_mul,Real.sqrt_zero] at z
  apply squeeze_zero_norm' _ z
  filter_upwards [bd] with t ht
  have h : MemLp (B.discrepancy b v t) 2 μ :=
    MemLp.of_bound (B.discrepancy_meas m v t).aestronglyMeasurable 3
      (Eventually.of_forall (fun u => B.discrepancy_bound b v t u))
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (sq_pair h ht.1).trans
    (mul_le_mul_of_nonneg_left ht.2 (integral_nonneg (fun _ => sq_nonneg _)))

end BoundaryFrame

end Matheron.Surface
