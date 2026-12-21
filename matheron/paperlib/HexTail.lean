import HexStride
import NormalTail

/-! The normal gaps, together with the cleared disks at every
sufficiently high level, give the whole half-ray. -/
open Set Filter Metric Matheron.Liu
open scoped Real
noncomputable section
namespace Matheron.DoubleTilt.Turn

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "V" => (X →L[ℝ] ℂ)
variable {S : Set X} {u v : X} {s : ℕ → ℂ} {F G : V → ℂ} {r : ℝ}

theorem radial_gaps (lim : SideLimit S u v s)
    (fact : ∀ t, exponentialTransform S t = F t * G t)
    (hr : 0 < r) (small : r < Real.pi / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc r (π-r),
      radialValue F v (((n:ℂ)*π+t)/π) ≠ 0 := by
  filter_upwards [gaps (side_sine lim fact) hr small,lim.nonzero] with n gap hs
  intro t ht hit
  exact gap.1 t ht ((on_axis (F := F) u v hs t).mpr hit)

theorem cleaned_tail (lim : SideLimit S u v s)
    (fact : ∀ t, exponentialTransform S t = F t * G t)
    (hr : 0 < r) (small : r < Real.pi / 2) (clear : ∀ᶠ n in atTop, Clean v F n r) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t → radialValue F v t ≠ 0 := by
  let A := fun (n : ℕ) (_ z : ℂ) => radialValue F v (((n:ℂ)*π+z)/π)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (clear.and (radial_gaps lim fact hr small))
  apply scale_tail
  refine propagate hr (A := A) (N := N) ?_ (hN N le_rfl).1
  intro n hn
  refine ⟨fun _ => Iff.rfl,(hN n hn).2,?_⟩
  intro _ z hz
  have mem : z - (π:ℂ) ∈ closedBall (0:ℂ) r := by
    simpa [mem_closedBall,dist_eq_norm] using hz
  have live := (hN (n+1) (Nat.le_succ_of_le hn)).1 _ mem
  rw [show (↑(n+1:ℕ):ℂ)*π + (z-π) = (n:ℂ)*π + z by push_cast; ring] at live
  exact live

end Matheron.DoubleTilt.Turn
