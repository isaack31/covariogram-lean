import DepthSlab
import PhysicalCaps
import WindowPairing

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

open Convex TauCeti
variable {hK : Body K}
namespace BoundaryFrame
variable (B : BoundaryFrame hK)

open Caps

/-- Each layer of scaled depth T has mass at most C T, with exactly
the constant from the physical shell estimate. -/
theorem slab_bound (hn : 1 ≤ n) {t T : ℝ} (ht : 0 < t)
    {f : V → ℝ} (mf : Measurable f) (pos : ∀ x, 0 ≤ f x) (hi : IntegrableOn f K volume)
    {C : ℝ} (bound : (∫ x in shell hK (t*T), f x) ≤ C * (t*T))
    {g : S × ℝ → ℝ} (hg : ∀ᵐ z ∂B.depths, g z ≤ B.weight t z * f (B.depthPoint t z)) :
    (∫⁻ z in {z : S × ℝ | z.2 < T}, ENNReal.ofReal (g z) ∂B.depths) ≤ ENNReal.ofReal (C*T) := by
  let A := shell hK (t*T)
  have m : MeasurableSet A := (shell_compact _ _).measurableSet
  have sub : A ⊆ K := fun _ h => h.1
  have b := ENNReal.ofReal_le_ofReal bound
  rw [ofReal_integral_eq_lintegral_ofReal (hi.mono_set sub) (.of_forall pos),
    ← inter_eq_self_of_subset_left sub, ← setLIntegral_indicator m,
    B.depth_volume hn ht (mf.ennreal_ofReal.indicator m),
    show C * (t*T) = t * (C*T) by ring, ENNReal.ofReal_mul ht.le] at b
  have cancel (x : ℝ≥0∞) : (ENNReal.ofReal t)⁻¹ * (ENNReal.ofReal t * x) = x := by
    rw [← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top,
      one_mul]
  have major := mul_le_mul_right b (ENNReal.ofReal t)⁻¹
  rw [cancel,cancel] at major
  rw [← lintegral_indicator (measurableSet_lt measurable_snd measurable_const)]
  refine le_trans (lintegral_mono_ae ?_) major
  filter_upwards [B.depth_shell ht T,hg] with z hz le
  by_cases h : z.2 < T
  · rw [indicator_of_mem h]
    by_cases hw : B.weight t z = 0
    · simpa [hw] using ENNReal.ofReal_le_ofReal le
    rw [indicator_of_mem (hz h hw),← ENNReal.ofReal_mul (B.weight_nonneg t z)]
    exact ENNReal.ofReal_le_ofReal le
  · rw [indicator_of_notMem h]
    exact bot_le

def sample (t : ℝ) (f : V → ℝ) (z : S × ℝ) := B.weight t z * f (B.depthPoint t z)

theorem sample_meas (t : ℝ) {f : V → ℝ} (m : Measurable f) :
    Measurable (B.sample t f) :=
  (B.weight_meas t).mul (m.comp (B.depthPoint_meas t))

theorem slab_energy (hn : 1 ≤ n) {t T : ℝ} (ht : 0 < t) (hT : 0 < T)
    {f : V → ℝ} (mf : Measurable f) (lp : MemLp f 2 (volume.restrict K))
    {C : ℝ} (hc : 0 ≤ C) (bound : (∫ x in shell hK (t*T), f x ^ 2) ≤ C * (t*T)) :
    MemLp (B.sample t f) 2 (B.law.prod (volume.restrict (Ioo 0 T))) ∧
    (∫ z, B.sample t f z ^ 2 ∂B.law.prod (volume.restrict (Ioo 0 T))) ≤ C*T := by
  have le : ∀ᵐ z ∂B.depths, B.sample t f z ^ 2 ≤ B.weight t z * f (B.depthPoint t z) ^ 2 := by
    have a : ∀ᵐ z ∂B.depths, 0 < z.2 := Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [a] with z hz
    rw [sample,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by rw [sq]; exact mul_le_of_le_one_right (B.weight_nonneg _ _) (B.weight_le_one ht hz)) (sq_nonneg _)
  have b := B.slab_bound hn ht (mf.pow_const 2) (fun _ => sq_nonneg _) lp.integrable_sq bound le
  rw [B.depth_restrict] at b
  have p : 0 ≤ᵐ[B.law.prod (volume.restrict (Ioo 0 T))] (fun z => B.sample t f z ^ 2) :=
    .of_forall (fun _ => sq_nonneg _)
  have i : Integrable (fun z => B.sample t f z ^ 2) (B.law.prod (volume.restrict (Ioo 0 T))) :=
    ⟨((B.sample_meas t mf).pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal p).mpr (lt_of_le_of_lt b ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i p,ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hc hT.le)] at b
  exact ⟨(memLp_two_iff_integrable_sq (B.sample_meas t mf).aestronglyMeasurable).mpr i,b⟩

end BoundaryFrame

end Matheron.Surface
