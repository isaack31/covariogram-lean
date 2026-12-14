import DepthWindow
import GeometricTrace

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

theorem sample_limit {f : V → ℝ} (c : Continuous f) (z : S × ℝ) :
    Tendsto (fun t => B.sample t f z) (𝓝[>] 0) (𝓝 (f (B.point z.1))) := by
  have hp : 0 < B.height z.1 := mul_pos (B.radius_pos _) (B.cosine_pos _)
  have w : Tendsto (fun t => B.weight t z) (𝓝[>] 0) (𝓝 1) := by
    have d : Continuous (fun t : ℝ => (1 - t*z.2/B.height z.1)^(n-1)) := by fun_prop
    have a : ∀ᶠ t : ℝ in 𝓝 0, t*z.2 < B.height z.1 :=
      (continuous_id.mul continuous_const).continuousAt.eventually
        (eventually_lt_nhds (show (0:ℝ)*z.2 < B.height z.1 by simpa using hp))
    refine Filter.Tendsto.congr' ?_ (show Tendsto (fun t => (1 - t*z.2/B.height z.1)^(n-1))
      (𝓝[>] 0) (𝓝 1) by simpa using d.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto)
    filter_upwards [a.filter_mono nhdsWithin_le_nhds] with t ht
    simp [weight,jacobi,ht]
  have d : Continuous (fun t : ℝ => f (B.depthPoint t z)) := by unfold depthPoint; fun_prop
  have h := w.mul (d.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  simpa only [sample,depthPoint,zero_smul,sub_zero,one_mul] using h

private theorem finite_band (v : V) : IsFiniteMeasure (B.depths.restrict (B.band v)) := by
  have m : B.depths.restrict (B.band v) ≤ B.depths.restrict {z : S × ℝ | z.2 < ‖v‖} :=
    Measure.restrict_mono (fun _ hz => B.band_lt hz) le_rfl
  rw [B.depth_restrict] at m
  exact ⟨lt_of_le_of_lt (m univ) (measure_lt_top _ _)⟩

private theorem band_eval (v : V) {f : V → ℝ} (c : Continuous f) :
    (∫ z in B.band v, f (B.point z.1) ∂B.depths) =
      ∫ u, f (B.point u) * |⟪B.dir u,v⟫| ∂B.law := by
  let : IsFiniteMeasure (B.depths.restrict (B.band v)) := B.finite_band v
  obtain ⟨R,b⟩ := hK.compact.exists_bound_of_continuousOn c.continuousOn
  have i : IntegrableOn (fun z : S × ℝ => f (B.point z.1)) (B.band v) B.depths :=
    (integrable_const R).mono'
      (show Continuous (fun z : S × ℝ => f (B.point z.1)) by fun_prop).aestronglyMeasurable
      (.of_forall fun z => b _ (B.inside z.1))
  rw [← integral_indicator (B.band_meas v),depths, integral_prod _
    (i.integrable_indicator (B.band_meas v))]
  apply integral_congr_ae
  filter_upwards with u
  change (∫ s in Ioi (0 : ℝ), (Iio |⟪B.dir u,v⟫|).indicator (fun _ => f (B.point u)) s) = _
  rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,setIntegral_const,smul_eq_mul,
    Measure.real, Real.volume_Ioo, sub_zero,ENNReal.toReal_ofReal (abs_nonneg _),mul_comm]

theorem continuous_window (v : V) {f : V → ℝ} (c : Continuous f) :
    Tendsto (fun t => B.windowMass v t f) (𝓝[>] 0)
      (𝓝 (∫ u, f (B.point u) * |⟪B.dir u,v⟫| ∂B.law)) := by
  let : IsFiniteMeasure (B.depths.restrict (B.band v)) := B.finite_band v
  obtain ⟨R,b⟩ := hK.compact.exists_bound_of_continuousOn c.continuousOn
  rw [← B.band_eval v c]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => |R|)
    (.of_forall fun t => (B.sample_meas t c.measurable).aestronglyMeasurable)
    ?_ (integrable_const _) (.of_forall (B.sample_limit c))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have a : ∀ᵐ z ∂B.depths, 0 < z.2 := Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [ae_restrict_of_ae a] with z hz
  by_cases hw : B.weight t z = 0
  · simp [sample,hw]
  rw [sample,norm_mul,Real.norm_of_nonneg (B.weight_nonneg t z)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (B.weight_le_one ht hz)).trans
    ((b _ (B.depthPoint_mem ht hz hw)).trans (le_abs_self _))

end BoundaryFrame

end Matheron.Surface
