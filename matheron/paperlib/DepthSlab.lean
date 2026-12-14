import DepthVolume
import CapShell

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

theorem weight_nonneg (t : ℝ) (z : S × ℝ) : 0 ≤ B.weight t z := by
  unfold weight jacobi
  split_ifs with h
  · have hp : 0 < B.height z.1 := mul_pos (B.radius_pos _) (B.cosine_pos _)
    exact pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ h.le hp.le)) _
  · exact le_rfl

theorem weight_le_one {t : ℝ} (ht : 0 < t) {z : S × ℝ} (hs : 0 < z.2) :
    B.weight t z ≤ 1 := by
  have hp : 0 < B.height z.1 := mul_pos (B.radius_pos _) (B.cosine_pos _)
  unfold weight jacobi
  split_ifs with h
  · exact pow_le_one₀ (sub_nonneg.mpr (div_le_one_of_le₀ h.le hp.le))
      (sub_le_self _ (div_nonneg (mul_pos ht hs).le hp.le))
  · exact zero_le_one

theorem depth_integral (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    {f : V → ℝ} (hf : Measurable f) :
    (∫ x in K, f x) = t * ∫ z, B.weight t z * f (B.depthPoint t z) ∂B.depths := by
  let d := fun z => ENNReal.ofReal (B.weight t z)
  have md : Measurable d := (B.weight_meas t).ennreal_ofReal
  have map : volume.restrict K =
      ENNReal.ofReal t • (B.depths.withDensity d).map (B.depthPoint t) := by
    apply Measure.ext_of_lintegral
    intro g hg
    rw [lintegral_smul_measure,lintegral_map hg (B.depthPoint_meas t),
      lintegral_withDensity_eq_lintegral_mul _ md (g := fun z => g (B.depthPoint t z))
        (hg.comp (B.depthPoint_meas t))]
    exact B.depth_volume hn ht hg
  rw [map,integral_smul_measure,ENNReal.toReal_ofReal ht.le,smul_eq_mul,
    integral_map (B.depthPoint_meas t).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul md (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [d,ENNReal.toReal_ofReal (B.weight_nonneg t _),smul_eq_mul]

theorem depthPoint_mem {t : ℝ} (ht : 0 < t) {z : S × ℝ} (hs : 0 < z.2)
    (hw : B.weight t z ≠ 0) : B.depthPoint t z ∈ K := by
  obtain ⟨u,s⟩ := z
  have h : t*s < B.radius u * B.cosine u := by
    by_contra he
    exact hw (by simp [weight,jacobi,height,he])
  have k := B.cosine_pos u
  have lo : 0 < B.radius u - t/B.cosine u*s := by
    rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ k]; exact h
  have h0 := interior_subset B.zero
  rw [B.depthPoint_eq,← B.centred_iff, smul_mem_iff_le_radialFun B.centred.isCompact
    (B.centred.convex.starConvex h0) h0 (ne_zero_of_mem_unit_sphere u) lo.le]
  exact sub_le_self _ (mul_pos (div_pos ht k) hs).le

theorem depth_restrict (T : ℝ) :
    B.depths.restrict {z : S × ℝ | z.2 < T} = B.law.prod (volume.restrict (Ioo 0 T)) := by
  have e : {z : S × ℝ | z.2 < T} = univ ×ˢ Iio T := by ext; simp
  rw [e,depths,← Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_restrict
    measurableSet_Iio,inter_comm,Ioi_inter_Iio]

theorem depth_shell {t : ℝ} (ht : 0 < t) (T : ℝ) :
    ∀ᵐ z ∂B.depths, z.2 < T → B.weight t z ≠ 0 →
      B.depthPoint t z ∈ Caps.shell hK (t*T) := by
  have a : ∀ᵐ z ∂B.depths, 0 < z.2 := Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem measurableSet_Ioi)
  have up : QuasiMeasurePreserving Prod.fst B.depths B.law :=
    Measure.quasiMeasurePreserving_fst
  filter_upwards [a,up.ae B.ray_normal,up.ae B.contact] with z hz e c
  intro h hw
  refine ⟨B.depthPoint_mem ht hz hw,B.dir z.1,B.dir_unit _,?_⟩
  change ⟪B.point z.1,B.dir z.1⟫ = hK.support 0 (B.dir z.1) at c
  rw [Caps.depth,depthPoint,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    e,mul_one,real_inner_comm,c,sub_sub_cancel]
  exact mul_le_mul_of_nonneg_left h.le ht.le

end BoundaryFrame

end Matheron.Surface
