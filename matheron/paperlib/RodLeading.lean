import RodPlane
import SegmentRows

/-! A ray with positive width in the first factor and zero width in
the second gives a period of the first rod. The same coefficient then
vanishes on every real transverse translate of that period. -/
open Set Filter MeasureTheory Matheron.Contact Matheron.Liu Matheron.Boundary
  Matheron.Boundary.Endpoint Matheron.Mean
open scoped Topology Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "W" => (X₂ →L[ℝ] ℂ)
local notation "Coords" => ((X₂ × X₂) × X₂)
variable {φ : E ≃L[ℝ] Coords} {K L P Q : Set E} {p q : E}
    {f g : V → ℂ} {a b : BaseContact K} {d l : ℕ} {k : ℕ → ℕ}
    {I J : Set (X₂ × X₂)} {F : Family I} {G : Family J}

open ConvexBody

theorem RayFamily.rod_plane {S : Figure} {u v c d : X₂}
    {U T : X₂ → ℂ → ℂ} {A : W → ℂ}
    (ray : RayFamily k ((S : Set X₂) + {c}) U) (other : RayFamily k (rod v + {d}) T)
    (hk : StrictMono k) (sym : -(S : Set X₂) = S) (shape : (S : Set X₂) = rod u)
    (body : Body (rod u + rod v)) (aa : AnalyticOnNhd ℂ A univ)
    (val : ∀ x z, A (z • Liu.axis x) = U x z)
    (prod : ∀ x z, U x z * T x z / (U x 0 * T x 0) =
      Liu.ray ((S : Set X₂) + {c} + (rod v + {d})) (Liu.axis x) z) :
    ∃ y : X₂, ∀ t : ℝ, let w := Endpoint.frequency (transverse u) y t
      w (u+u) ≠ 0 ∧ Complex.exp (w (u+u)) = 1 ∧ A w = 0 := by
  obtain ⟨B,C,ab,ac,eq,_,line⟩ := other.product_right (SignedCaps.shifted body (c+d)) ray
    (fun x z => by
      rw [mul_comm (T x z),mul_comm (T x 0),prod,shape,add_add_add_comm,singleton_add_singleton])
  have same : C = A := by
    funext w
    refine sub_eq_zero.mp (from_axes (ac.sub aa) ?_ w)
    intro x z
    exact sub_eq_zero.mpr ((line x z).trans (val x z).symm)
  subst C
  obtain ⟨D,ad,factor,_⟩ := remove_translation body.compact (c+d) ab eq
  have pos := vol_pos body
  rw [rod_area] at pos
  let n := transverse v
  have nz : ⟪n,u⟫ ≠ 0 := by
    rw [show n = transverse v from rfl,transverse_apply]
    have flip : wedge v u = -wedge u v := by unfold wedge; ring
    rw [flip,neg_ne_zero]
    intro bad
    simp [bad] at pos
  have width : 0 < S.innerSupportFun n := by
    rcases lt_or_gt_of_ne nz with h|h
    · have mem : -u ∈ (S : Set X₂) := by rw [shape]; exact left_mem_segment _ _ _
      exact lt_of_lt_of_le (by rw [inner_neg_left,real_inner_comm,neg_pos]; exact h)
        (inner_le_innerSupportFun n mem)
    have mem : u ∈ (S : Set X₂) := by rw [shape]; exact right_mem_segment _ _ _
    exact lt_of_lt_of_le (by rw [real_inner_comm]; exact h) (inner_le_innerSupportFun n mem)
  obtain ⟨z,hz⟩ := (ray.infinite_zeros hk sym width).nonempty
  let w := z • Liu.axis n
  have vanish : w v = 0 := by
    change z * (⟪transverse v,v⟫:ℂ) = _
    rw [transverse_apply,wedge,sub_self,Complex.ofReal_zero,mul_zero]
  have hit : A w = 0 := (val n z).trans hz
  obtain ⟨nonzero,per,zeros⟩ := period_plane body aa ad
    (fun x => (factor x).trans (mul_comm _ _)) vanish hit
  have pure : z.re = 0 := by
    have e := congrArg norm per
    rw [Complex.norm_exp,norm_one,Real.exp_eq_one_iff,map_add,Complex.add_re] at e
    have re : (w u).re = 0 := by linarith
    change (z * (⟪n,u⟫:ℂ)).re = 0 at re
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at re
    exact (mul_eq_zero.mp re).resolve_right nz
  refine ⟨z.im • n,?_⟩
  intro t ξ
  have loc : ξ u = w u := by
    rw [show ξ = Endpoint.frequency (transverse u) (z.im • n) t from rfl,
      frequency_plane,real_inner_smul_left,Complex.ofReal_mul]
    change _ = z * (⟪n,u⟫:ℂ)
    have e := Complex.re_add_im z
    rw [pure,Complex.ofReal_zero,zero_add] at e
    rw [← mul_assoc,mul_comm Complex.I,e]
  have period : ξ (u+u) = w (u+u) := by rw [map_add,loc,map_add]
  exact ⟨period.symm ▸ nonzero,by rw [period,per],zeros _ loc⟩

end Matheron.DoubleTilt
