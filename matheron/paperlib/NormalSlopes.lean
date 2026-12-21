import ArcCoordinates
import ReverseNormals

/-! Transform an open cone of Euclidean normals into the interval of
support slopes in a sheared chart. Both inclusions hold at every point. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

open Matheron.Surface

namespace ArcChart

variable (A : ArcChart)

def cone (R : ℝ) : Set E := {v | |⟪A.e 0,v⟫| < R*⟪A.e 1,v⟫}

theorem cone_open (R : ℝ) : IsOpen (A.cone R) :=
  isOpen_lt (continuous_const.inner continuous_id).abs
    (continuous_const.mul (continuous_const.inner continuous_id))

private theorem slope_iff {q R u : ℝ} (shear : |q*R| ≤ 1/4) :
    u ∈ Ioo (-(R/(1-q*R))) (R/(1+q*R)) ↔ |u| < R*(1-q*u) := by
  obtain ⟨lo,hi⟩ := abs_le.mp shear
  rw [mem_Ioo,← neg_div,div_lt_iff₀ (by linarith : 0 < 1-q*R),
    lt_div_iff₀ (by linarith : 0 < 1+q*R),abs_lt]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

private theorem scale_pos {x y q R : ℝ} (pr : 0 < R) (shear : |q*R| ≤ 1/4)
    (lt : |x| < R*y) : 0 < y + q*x := by
  have py : 0 < y := pos_of_mul_pos_right ((abs_nonneg x).trans_lt lt) pr.le
  have e : |q*x| ≤ 1/4*y := by
    rw [abs_mul]
    rw [abs_mul,abs_of_pos pr] at shear
    exact (mul_le_mul_of_nonneg_left lt.le (abs_nonneg q)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right shear py.le)
  linarith [(abs_le.mp e).1]

theorem normal_strip (K : Set E) {R : ℝ} (pr : 0 < R) (shear : |A.q*R| ≤ 1/4) :
    normalPatch K (A.cone R) = A.strip K (-(R/(1-A.q*R))) (R/(1+A.q*R)) := by
  ext y
  constructor
  · rintro ⟨hy,v,hv,_,sup⟩
    let x := ⟪A.e 0,v⟫
    let D := ⟪A.e 1,v⟫ + A.q*x
    change |x| < R*⟪A.e 1,v⟫ at hv
    have pd : 0 < D := scale_pos pr shear hv
    have eq : D*(x/D) = x := mul_div_cancel₀ _ pd.ne'
    refine ⟨hy,x/D,(slope_iff shear).mpr ?_,fun z hz => ?_⟩
    · rw [abs_div,abs_of_pos pd,div_lt_iff₀ pd]
      rw [show R*(1-A.q*(x/D))*D = R*(D-A.q*x) by
        linear_combination -R*A.q*eq]
      simpa only [D,add_sub_cancel_right] using hv
    · apply le_of_mul_le_mul_left _ pd
      have h := sub_nonpos.mpr (sup z hz)
      rw [A.inner_diff v z y] at h
      change x * _ - D * _ ≤ 0 at h
      rw [mul_sub,mul_sub D,← mul_assoc,← mul_assoc D (x/D),eq]
      linarith only [h]
  · rintro ⟨hy,u,hu,sup⟩
    let w := u • A.e 0 + (1-A.q*u) • A.e 1
    have h₀ : ⟪A.e 0,w⟫ = u := by
      simp [w,inner_add_right,real_inner_smul_right,A.e.inner_eq_ite]
    have h₁ : ⟪A.e 1,w⟫ = 1-A.q*u := by
      simp [w,inner_add_right,real_inner_smul_right,A.e.inner_eq_ite]
    have hw : |⟪A.e 0,w⟫| < R*⟪A.e 1,w⟫ := by
      rw [h₀,h₁]
      exact (slope_iff shear).mp hu
    have ne : w ≠ 0 := by
      intro e
      simp [e] at hw
    have pos := inv_pos.mpr (norm_pos_iff.mpr ne)
    refine ⟨hy,‖w‖⁻¹ • w,?_,norm_smul_inv_norm (𝕜 := ℝ) ne,fun z hz => ?_⟩
    · change |⟪A.e 0,‖w‖⁻¹ • w⟫| < R*⟪A.e 1,‖w‖⁻¹ • w⟫
      rw [real_inner_smul_right,real_inner_smul_right,abs_mul,abs_of_pos pos,mul_left_comm R]
      exact mul_lt_mul_of_pos_left hw pos
    · rw [real_inner_smul_left,real_inner_smul_left]
      apply mul_le_mul_of_nonneg_left _ pos.le
      rw [← sub_nonpos,A.inner_diff w z y,h₀,h₁]
      linarith only [sup z hz]

end ArcChart
end Matheron.Contact
