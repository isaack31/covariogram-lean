import NormalTail
import PhaseTail
import Mathlib.Data.ZMod.Basic

/-! In the order-two case a transverse column of opposite parity avoids
the singular grid at two consecutive levels of the same parity. -/
open Set Filter Metric Matheron.Liu
open scoped Real Pointwise Topology
noncomputable section
namespace Matheron.DoubleTilt.Turn

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "V" => (X →L[ℝ] ℂ)
variable {S : Set X} {u v : X} {s : ℕ → ℂ} {F G : V → ℂ}

def Clean (v : X) (F : V → ℂ) (n : ℕ) (r : ℝ) : Prop :=
  ∀ z ∈ closedBall (0:ℂ) r, radialValue F v ((n*π+z)/π) ≠ 0

theorem clean_iff_clear {n : ℕ} {r : ℝ} (u : X) (hs : s n ≠ 0) :
    Clean v F n r ↔ Clear (rescale u v s F n) 0 0 r := by
  constructor
  · exact fun h z hz e => h z hz ((on_axis u v (F := F) hs z).mp e)
  exact fun h z hz e => h z hz ((on_axis u v (F := F) hs z).mpr e)

theorem clean_next_two {n : ℕ} {r : ℝ} (hs : s n ≠ 0)
    (a : Clear (rescale u v s F n) 0 ((2*π:ℝ):ℂ) r) : Clean v F (n+2) r := by
  intro z hz hit
  apply a (((2*π:ℝ):ℂ)+z) (by simpa [mem_closedBall,dist_eq_norm] using hz)
  apply (on_axis u v (F := F) hs _).mpr
  rw [show n*(π:ℂ)+(((2*π:ℝ):ℂ)+z) = ((↑(n+2:ℕ)):ℂ)*π+z by push_cast; ring]
  exact hit

theorem stride_column (n : ℕ) :
    ∃ p ∈ Icc (1:ℕ) 2, p • (1:ZMod 2) + n • (1:ZMod 2) ≠ 0 ∧
      p • (1:ZMod 2) + (n+2) • (1:ZMod 2) ≠ 0 := by
  have two : (2:ℕ) • (1:ZMod 2) = 0 := by rw [two_smul]; decide
  have step : (n+2) • (1:ZMod 2) = n • (1:ZMod 2) := by
    rw [add_smul,two,add_zero]
  rw [step]
  by_cases hn : n • (1:ZMod 2) = 0
  · have off : (1:ℕ) • (1:ZMod 2) + n • (1:ZMod 2) ≠ 0 := by
      rw [one_smul,hn,add_zero]
      exact one_ne_zero
    exact ⟨1,⟨le_rfl,by decide⟩,off,off⟩
  have off : (2:ℕ) • (1:ZMod 2) + n • (1:ZMod 2) ≠ 0 := by
    rw [two,zero_add]
    exact hn
  exact ⟨2,⟨by decide,le_rfl⟩,off,off⟩

theorem two_turns {A B : ℕ → ℂ → ℂ → ℂ} (lim : SineLimit A B)
    (da : ∀ n, Differentiable ℂ (Function.uncurry (A n)))
    (db : ∀ n, Differentiable ℂ (Function.uncurry (B n))) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p ∈ Icc (1:ℕ) 2, ∀ᶠ n in atTop,
      ConjugateZeros (A n) (B n) → Separate (A n) (B n) (p*π) 0 (4*r) →
      Separate (A n) (B n) (p*π) (2*π) (4*r) → Joined (A n) (B n) (2*π) r := by
  apply (finite_Icc _ _).eventually_all.mpr
  intro p hp
  have pos : 0 < p := hp.1
  exact join_turns lim (Complex.ofReal_ne_zero.mpr (mul_pos (Nat.cast_pos.mpr pos) Real.pi_pos).ne')
    (by push_cast; exact Complex.sin_nat_mul_pi p)
    (by push_cast; exact Complex.sin_two_pi) da db

theorem stride (body : Body S) (sym : -S = S) (lim : SideLimit S u v s)
    (h : SingularGrid S u v (1 : ZMod 2) 1) {F G : V → ℂ}
    (df : AnalyticOnNhd ℂ F univ) (dg : AnalyticOnNhd ℂ G univ)
    (fact : ∀ t, exponentialTransform S t = F t * G t) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop,
      (Clean v F n r ∧ Clean v F (n+2) r) ∨ (Clean v G n r ∧ Clean v G (n+2) r) := by
  have turns := two_turns (side_sine lim fact) (analytic u v s df) (analytic u v 1 dg)
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, r < π/4 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  filter_upwards [small,turns] with r lr move
  have lt : 4*r < π := by linarith
  filter_upwards [lim.nonzero,(finite_Icc _ _).eventually_all.mpr move] with n hs turnsN
  obtain ⟨p,hp,a,b⟩ := stride_column n
  have left : Regular S u v n (p*π) 0 (4*r) := by simpa using h.at_level lt n p 0 a
  have right : Regular S u v n (p*π) (2*π) (4*r) := by simpa using h.at_level lt n p 2 b
  have real := rescale_conjugate body sym u v fact hs
  rcases turnsN p hp real (left.separate df dg fact hs) (right.separate df dg fact hs) with x|x
  · exact .inl ⟨(clean_iff_clear u hs).mpr x.1,clean_next_two hs x.2⟩
  have h1 : (1:ℕ → ℂ) n ≠ 0 := by simp
  exact .inr ⟨(clean_iff_clear u h1).mpr x.1,clean_next_two h1 x.2⟩

end Matheron.DoubleTilt.Turn
