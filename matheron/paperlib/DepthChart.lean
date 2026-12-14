import BoundaryShell
import DepthRay
import CapContraction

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

abbrev centred : ConvexBody V := -B.centre +ᵥ body hK
def radius (u : S) := radialFun (B.centred : Set V) u.val
def cosine := radialCosAngle (B.centred : Set V)
def height (u : S) := B.radius u * B.cosine u
def ray (u : S) := (B.cosine u)⁻¹ • u.val
def depthPoint (t : ℝ) (z : S × ℝ) := B.point z.1 - t • (z.2 • B.ray z.1)
def weight (t : ℝ) (z : S × ℝ) := jacobi (n-1) (B.height z.1) t z.2
def depths := B.law.prod (volume.restrict (Ioi (0 : ℝ)))

theorem radius_pos (u : S) : 0 < B.radius u :=
  radialFun_pos_of_zero_mem_interior B.centred.isCompact B.zero (ne_zero_of_mem_unit_sphere u)

theorem cosine_pos (u : S) : 0 < B.cosine u := radialCosAngle_pos B.centred.isCompact B.zero u

theorem cosine_meas : Measurable B.cosine :=
  measurable_radialCosAngle B.centred.isCompact B.centred.convex B.zero

theorem radius_meas : Measurable B.radius := by
  obtain ⟨_,lip⟩ := lipschitzWith_radialFun_on_sphere B.centred.isCompact B.centred.convex B.zero
  exact lip.continuous.measurable

theorem ray_meas : Measurable B.ray := B.cosine_meas.inv.smul measurable_subtype_coe

theorem depthPoint_meas (t : ℝ) : Measurable (B.depthPoint t) :=
  by
    have := B.ray_meas
    unfold depthPoint
    fun_prop

theorem weight_meas (t : ℝ) : Measurable (B.weight t) := by
  have h : Measurable B.height := B.radius_meas.mul B.cosine_meas
  unfold weight jacobi
  exact Measurable.ite (measurableSet_lt (measurable_const.mul measurable_snd)
    (h.comp measurable_fst)) (by fun_prop) measurable_const

theorem depthPoint_eq (t s : ℝ) (u : S) :
    B.depthPoint t (u,s) = B.centre + (B.radius u - t/B.cosine u*s) • u.val := by
  change B.point u - t • (s • (B.cosine u)⁻¹ • u.val) = _
  rw [B.chart, smul_smul, smul_smul, sub_smul, ← add_sub_assoc]
  have e : t * s * (B.cosine u)⁻¹ = t / B.cosine u * s := by rw [div_eq_mul_inv]; ring
  rw [e]; rfl

theorem centred_iff (y : V) : y ∈ (B.centred : Set V) ↔ B.centre + y ∈ K := by
  rw [centred, ConvexBody.coe_vadd]
  constructor
  · rintro ⟨x,hx,rfl⟩
    change x ∈ K at hx
    simpa using hx
  · intro hx
    exact ⟨B.centre + y,hx,neg_add_cancel_left B.centre y⟩

theorem ray_normal : ∀ᵐ u ∂B.law, ⟪B.dir u,B.ray u⟫ = 1 := by
  have ac : B.law ≪ (volume : Measure V).toSphere := by
    rw [B.polar]; exact withDensity_absolutelyContinuous _ _
  filter_upwards [B.contact,(ae_differentiableAt_radialExt B.centred.isCompact
    B.centred.convex B.zero).filter_mono ac.ae_le] with u hu hd
  have ang : B.cosine u = ⟪u.val,B.dir u⟫ := by
    apply radialCosAngle_eq_inner_of_support B.centred.isCompact B.zero hd (B.dir_unit u)
    intro y hy
    have m := Caps.depth_nonneg hK (B.dir u) ((B.centred_iff y).mp hy)
    change ⟪B.point u,B.dir u⟫ = _ at hu
    rw [B.chart,inner_add_left] at hu
    rw [inner_sub_left]
    rw [Caps.depth,real_inner_comm,inner_add_left] at m
    change ⟪B.centre, B.dir u⟫ + ⟪radialBoundaryMap (B.centred : Set V) u, B.dir u⟫ =
      hK.support 0 (B.dir u) at hu
    linarith
  rw [ray,real_inner_smul_right,real_inner_comm,← ang,inv_mul_cancel₀ (B.cosine_pos u).ne']

end BoundaryFrame

end Matheron.Surface
