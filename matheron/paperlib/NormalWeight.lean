import NormalKernel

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

private theorem weight_loss {f : ℝ → S × ℝ → ℝ} (m : ∀ t, Measurable (f t))
    {G : S × ℝ → ℝ} (int : Integrable G B.depths) (bd : ∀ t z, ‖f t z‖ ≤ G z) :
    Tendsto (fun t : ℝ => (∫ z, f t z ∂B.depths) -
      ∫ z, B.weight t⁻¹ z * f t z ∂B.depths) atTop (𝓝 0) := by
  have pos : ∀ᵐ z ∂B.depths, 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  have le (t : ℝ) (ht : 0 < t) (z : S × ℝ) (hz : 0 < z.2) : B.weight t⁻¹ z ≤ 1 :=
    B.weight_le_one (inv_pos.mpr ht) hz
  let d := fun (t : ℝ) z => (1 - B.weight t⁻¹ z) * f t z
  have err (t : ℝ) (ht : 0 < t) (z : S × ℝ) (hz : 0 < z.2) :
      ‖d t z‖ ≤ (1 - B.weight t⁻¹ z) * G z := by
    rw [show d t z = _ from rfl,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (le t ht z hz))]
    exact mul_le_mul_of_nonneg_left (bd t z) (sub_nonneg.mpr (le t ht z hz))
  have small : Tendsto (fun t => ∫ z, d t z ∂B.depths) atTop (𝓝 (∫ _z, (0:ℝ) ∂B.depths)) := by
    refine tendsto_integral_filter_of_dominated_convergence G
      (.of_forall fun t => ((measurable_const.sub (B.weight_meas t⁻¹)).mul
        (m t)).aestronglyMeasurable) ?_ int ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      filter_upwards [pos] with z hz
      exact (err t ht z hz).trans (mul_le_of_le_one_left
        ((norm_nonneg _).trans (bd t z)) (sub_le_self _ (B.weight_nonneg _ _)))
    filter_upwards [pos] with z hz
    have w : Tendsto (fun t : ℝ => B.weight t⁻¹ z) atTop (𝓝 1) := by
      have l := (B.sample_limit (f := fun _ => 1) continuous_const z).comp
        tendsto_inv_atTop_nhdsGT_zero
      simpa only [Function.comp_def,sample,mul_one] using l
    have lim := ((tendsto_const_nhds (x := (1:ℝ))).sub w).mul_const (G z)
    rw [sub_self,zero_mul] at lim
    exact squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun t ht => err t ht z hz) lim
  rw [integral_zero] at small
  refine small.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have i := int.mono' (m t).aestronglyMeasurable (.of_forall (bd t))
  have j : Integrable (fun z => B.weight t⁻¹ z * f t z) B.depths := by
    refine int.mono' ((B.weight_meas t⁻¹).mul (m t)).aestronglyMeasurable ?_
    filter_upwards [pos] with z hz
    rw [norm_mul,Real.norm_of_nonneg (B.weight_nonneg _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (le t ht z hz)).trans (bd t z)
  rw [← integral_sub i j]
  simp only [d,sub_mul,one_mul]

/-- The factor from the volume element can be inserted in the comparison
term, even though its Fourier tilt varies with the scale. -/
theorem normal_weight_error {L : Set (EuclideanSpace ℝ (Fin n))} (hL : Body L)
    {D : C(V,V)} (range : ∀ x, D x ∈ L) (b : Cutoff) (ψ : C(V,ℝ)) :
    Tendsto (fun t : ℝ => areaTest (surface (body hK)) (ψ * radialMean D b t) -
      ∫ z, B.weight t⁻¹ z * B.normalKernel D b ψ t z ∂B.depths) atTop (𝓝 0) := by
  obtain ⟨G,i,bd⟩ := B.normalKernel_bound hL range b ψ
  refine (B.weight_loss (B.normalKernel_meas D b ψ) i bd).congr' (.of_forall fun t => ?_)
  rw [B.normalKernel_integral D b ψ t
    (i.mono' (B.normalKernel_meas D b ψ t).aestronglyMeasurable (.of_forall (bd t)))]

end BoundaryFrame

end Matheron.Surface
