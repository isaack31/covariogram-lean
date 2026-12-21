import HexStride
import HexAxis
import TurnBranches

/-! No real zero can lie between the small central disk and the
two clean odd disks. Thus the count is unchanged up to radius π. -/
open Set Metric
open scoped Real
noncomputable section
namespace Matheron.DoubleTilt.Turn

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "V" => (X →L[ℝ] ℂ)
variable {v : X} {F : V → ℂ} {r : ℝ} {j : ℕ}

private theorem side_clear (pj : 0 < j) (left : Clean v F (2*j-1) r)
    (right : Clean v F (2*j+1) r)
    (between : ∀ n ≥ 2*j-1, ∀ t ∈ Icc r (π-r),
      radialValue F v (((n:ℂ)*π+t)/π) ≠ 0)
    (t : ℝ) (low : r ≤ |t|) (high : |t| ≤ π) :
    radialValue F v ((2*j*π+(t:ℂ))/π) ≠ 0 := by
  rcases le_total 0 t with pos|neg
  · rw [abs_of_nonneg pos] at low high
    by_cases sep : t ≤ π-r
    · simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        between (2*j) (by omega) t ⟨low,sep⟩
    have mem : ((t-π:ℝ):ℂ) ∈ closedBall (0:ℂ) r := by
      rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_le]
      constructor <;> linarith
    have h := right _ mem
    rwa [show ((↑(2*j+1:ℕ)):ℂ)*π + ((t-π:ℝ):ℂ) = 2*j*π+(t:ℂ) by
      push_cast; ring] at h
  rw [abs_of_nonpos neg] at low high
  have shift : ((↑(2*j-1:ℕ)):ℂ)*π + ((π+t:ℝ):ℂ) = 2*j*π+(t:ℂ) := by
    rw [Nat.cast_sub (show 1 ≤ 2*j by omega)]
    push_cast
    ring
  by_cases near : π+t ≤ r
  · have mem : ((π+t:ℝ):ℂ) ∈ closedBall (0:ℂ) r := by
      rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_le]
      constructor <;> linarith
    have h := left _ mem
    rwa [shift] at h
  have h := between (2*j-1) le_rfl (π+t) ⟨by linarith,by linarith⟩
  rwa [shift] at h

theorem disk_count (pj : 0 < j) (hr : 0 < r) (small : r < π / 2)
    (df : AnalyticOnNhd ℂ F univ)
    (real : ∀ z, radialValue F v z = 0 → (z.re:ℂ) = z)
    (left : Clean v F (2*j-1) r) (right : Clean v F (2*j+1) r)
    (between : ∀ n ≥ 2*j-1, ∀ t ∈ Icc r (π-r),
      radialValue F v (((n:ℂ)*π+t)/π) ≠ 0)
    (one : count (fun z : ℂ => radialValue F v ((2*j*π+z)/π)) r = 1) :
    count (fun z : ℂ => radialValue F v ((2*j*π+z)/π)) π = 1 := by
  let g (z : ℂ) := radialValue F v ((2*j*π+z)/π)
  have dg : Differentiable ℂ g := by
    have d : Differentiable ℂ F := fun w => (df w (mem_univ _)).differentiableAt
    have line : Differentiable ℂ (fun z : ℂ => ((2*j*π+z)/π) • fourierAxis v) := by fun_prop
    exact d.comp line
  have cap (z : ℂ) (hz : z ∈ closedBall (0:ℂ) π) (hit : g z = 0) :
      z ∈ ball (0:ℂ) r := by
    let w : ℂ := (2*j*π+z)/π
    have wr : (w.re:ℂ) = w := real w hit
    let t : ℝ := w.re*π - 2*j*π
    have et : (t:ℂ) = z := by
      unfold t
      push_cast
      rw [wr]
      unfold w
      rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
      ring
    have high := mem_closedBall_zero_iff.mp hz
    rw [← et,Complex.norm_real,Real.norm_eq_abs] at high
    rw [mem_ball,dist_zero_right,← et,Complex.norm_real,Real.norm_eq_abs]
    by_contra! low
    apply side_clear pj left right between t low high
    rw [et]
    exact hit
  have le : r ≤ π := by linarith
  have free (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : g z ≠ 0 := by
    intro hit
    have h := cap z (closedBall_subset_closedBall le (sphere_subset_closedBall hz)) hit
    exact (mem_ball.mp h).ne (mem_sphere.mp hz)
  obtain ⟨T,mem,sub,_,sum⟩ := roots dg hr free
  have cover (z : ℂ) (hz : z ∈ closedBall (0:ℂ) π) (hit : g z = 0) : z ∈ T :=
    (mem z).mpr ⟨ball_subset_closedBall (cap z hz hit),hit⟩
  exact (count_on cover (sub.trans (ball_subset_ball le))).trans (sum.symm.trans one)

end Matheron.DoubleTilt.Turn
