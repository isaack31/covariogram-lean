import HexCount
import HexStride
import HexParity

/-! At high levels the small normal disk contains a root of one
factor, counted once. Each parity class has a fixed free factor. -/
open Set Filter Metric Matheron.Liu
open scoped Real Pointwise Topology
noncomputable section
namespace Matheron.DoubleTilt.Turn

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "V" => (X →L[ℝ] ℂ)
variable {S : Set X} {u v : X} {s : ℕ → ℂ} {F G : V → ℂ} {r : ℝ}

def slice (v : X) (F : V → ℂ) (n : ℕ) (z : ℂ) := radialValue F v ((n*π+z)/π)

theorem clean_count (lim : SideLimit S u v s)
    (df : AnalyticOnNhd ℂ F univ) (dg : AnalyticOnNhd ℂ G univ)
    (fact : ∀ t, exponentialTransform S t = F t * G t)
    (hr : 0 < r) (small : r < π / 2) :
    ∀ᶠ n in atTop, Clean v G n r →
      count (slice v F n) r = 1 ∧ ∃ z ∈ ball (0:ℂ) r, slice v F n z = 0 := by
  filter_upwards [normal_count (side_sine lim fact) (analytic u v s df) (analytic u v 1 dg)
    hr small,lim.nonzero] with n use hs
  intro clear
  have diff : Differentiable ℂ (slice v F n) := by
    have d : Differentiable ℂ F := fun w => (df w (mem_univ _)).differentiableAt
    exact d.comp (show Differentiable ℂ (fun z : ℂ => ((n*π+z)/π) • fourierAxis v) by fun_prop)
  have link (z : ℂ) : rescale u v s F n 0 z = s n * slice v F n z := by
    have e : (0:ℂ) • fourierAxis u = 0 := zero_smul ℂ (fourierAxis u)
    simp only [rescale,slice,coord,zero_div,e,zero_add,radialValue]
  have one := use diff hs link ((clean_iff_clear (s := 1) u (by simp)).mp clear)
  refine ⟨one,?_⟩
  by_contra! no
  have zero : count (slice v F n) r = 0 := by
    apply finsum_mem_eq_zero_of_forall_eq_zero
    intro z hz
    simp [analyticOrderNatAt,analyticOrderAt_eq_zero.mpr (Or.inr (no z hz))]
  exact one_ne_zero (one.symm.trans zero)

def Settled (v : X) (F G : V → ℂ) (r : ℝ) : Prop :=
  ((∀ᶠ j in atTop, Clean v F (2*j) r) ∨ (∀ᶠ j in atTop, Clean v G (2*j) r)) ∧
  ((∀ᶠ j in atTop, Clean v F (2*j+1) r) ∨ (∀ᶠ j in atTop, Clean v G (2*j+1) r))

theorem settled (body : Body S) (sym : -S = S) (lim : SideLimit S u v s)
    (h : SingularGrid S u v (1 : ZMod 2) 1)
    (df : AnalyticOnNhd ℂ F univ) (dg : AnalyticOnNhd ℂ G univ)
    (fact : ∀ t, exponentialTransform S t = F t * G t) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Settled v F G r := by
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, r < π/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  filter_upwards [stride body sym lim h df dg fact,small,
    show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin] with r step lt hr
  apply parity_tail (P := fun n => Clean v F n r) (Q := fun n => Clean v G n r) step
  filter_upwards [clean_count lim df dg fact hr lt] with n law
  rintro ⟨a,b⟩
  obtain ⟨z,hz,hit⟩ := (law b).2
  exact a z (ball_subset_closedBall hz) hit

end Matheron.DoubleTilt.Turn
