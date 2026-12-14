import DepthSlab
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

open scoped Classical

private theorem towards_centre {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (u : S)
    (hw : B.weight t (u,s) ≠ 0) {v : V}
    (mem : (B.height u / s) • v ∈ (B.centred : Set V)) :
    B.depthPoint t (u,s) + t • v ∈ K := by
  let a := t*s / B.height u
  have hp : 0 < B.height u := mul_pos (B.radius_pos _) (B.cosine_pos _)
  have cut : t*s < B.height u := by
    by_contra he
    exact hw (by simp [weight,jacobi,he])
  have ha : 0 < a := div_pos (mul_pos ht hs) hp
  have h := hK.convex (B.inside u) ((B.centred_iff _).mp mem)
    (sub_nonneg.mpr ((div_lt_one hp).mpr cut).le) ha.le (sub_add_cancel _ _)
  have e : a * (B.height u/s) = t := by unfold a; field_simp
  have d : a * B.radius u = t/B.cosine u * s := by
    have hr := B.radius_pos u
    have := B.cosine_pos u
    unfold a height
    field_simp
  rw [B.chart,show radialBoundaryMap ((-B.centre +ᵥ body hK : ConvexBody V) : Set V) u =
    B.radius u • u.val from rfl,sub_smul,one_smul,smul_add,smul_add,smul_smul,smul_smul,
    e,d] at h
  rw [B.depthPoint_eq,sub_smul]
  convert h using 1
  abel

/-- All translated exits live in one fixed strip, even when the rays
are not perpendicular to the supporting hyperplanes. -/
theorem exit_support (v : V) :
    ∃ T : ℝ, ‖v‖ < T ∧ ∀ t : ℝ, 0 < t → ∀ z : S × ℝ, T ≤ z.2 →
      B.weight t z ≠ 0 → Exit.test K (t • v) (B.depthPoint t z) = 0 := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp B.zero)
  obtain ⟨R,bd⟩ := B.centred.isCompact.isBounded.exists_norm_le
  let T := max (‖v‖+1) (R*‖v‖/r)
  have hv : ‖v‖ < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨T,hv,fun t ht z hz hw => ?_⟩
  have hs : 0 < z.2 := lt_of_le_of_lt (norm_nonneg v) (hv.trans_le hz)
  have b : B.height z.1 ≤ R := by
    have m := bd _ ((B.centred_iff _).mpr (show B.centre + B.radius z.1 • z.1.val ∈ K by
      have := B.inside z.1
      rw [B.chart] at this
      exact this))
    rw [norm_smul, Real.norm_of_nonneg (B.radius_pos _).le, norm_eq_of_mem_sphere, mul_one] at m
    exact (mul_le_of_le_one_right (B.radius_pos _).le (radialCosAngle_le_one _ _)).trans m
  have m (w : V) (eq : ‖w‖ = ‖v‖) : B.depthPoint t z + t • w ∈ K := by
    refine B.towards_centre ht hs z.1 hw (hb ?_)
    have hp : 0 < B.height z.1 := mul_pos (B.radius_pos _) (B.cosine_pos _)
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (div_pos hp hs).le,
      eq,div_mul_eq_mul_div,div_le_iff₀ hs,mul_comm r]
    exact (mul_le_mul_of_nonneg_right b (norm_nonneg v)).trans
      ((div_le_iff₀ hr).mp ((le_max_right _ _).trans hz))
  have neg := m (-v) (norm_neg v)
  rw [smul_neg,← sub_eq_add_neg] at neg
  rw [Exit.test_exit _ _ (B.depthPoint_mem ht hs hw)]
  simp [neg,m v rfl]

end BoundaryFrame

end Matheron.Surface
