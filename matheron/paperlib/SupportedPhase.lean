import FirstDerivative

/-! Spatial cuts by contact points of supporting lines. Every choice
of minimizer works, including endpoints of an exposed interval. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
open MeasureTheory Real Matheron.Contact.Oscillation
open scoped ENNReal

structure SupportedPhase where
  domain : Set ℝ
  φ : ℝ → ℝ
  atSlope : ℝ → ℝ
  measurable : Measurable φ
  convex : ConvexOn ℝ domain φ
  mem : ∀ s, atSlope s ∈ domain
  support : ∀ s, ∀ x ∈ domain, s * (x - atSlope s) ≤ φ x - φ (atSlope s)

namespace SupportedPhase
variable (p : SupportedPhase) {x y r s t k : ℝ} {n m : ℕ}

theorem mono : Monotone p.atSlope := by
  intro r s h
  rcases h.eq_or_lt with rfl|e
  · exact le_rfl
  by_contra! gt
  linarith only [p.support r _ (p.mem s), p.support s _ (p.mem r),
    mul_pos (sub_pos.mpr e) (sub_pos.mpr gt)]

theorem above (hx : x ∈ p.domain) (hy : y ∈ p.domain)
    (sx : p.atSlope s ≤ x) (xy : x < y) : s ≤ sec p.φ x y := by
  rcases sx.eq_or_lt with e|lt
  · subst x
    exact (le_div_iff₀ (sub_pos.mpr xy)).mpr (p.support s _ hy)
  exact ((le_div_iff₀ (sub_pos.mpr lt)).mpr (p.support s _ hx)).trans
    (p.convex.slope_mono_adjacent (p.mem _) hy lt xy)

theorem below (hx : x ∈ p.domain) (hy : y ∈ p.domain)
    (xy : x < y) (ys : y ≤ p.atSlope s) : sec p.φ x y ≤ s := by
  rcases ys.eq_or_lt with e|lt
  · subst y
    exact (div_le_iff₀ (sub_pos.mpr xy)).mpr (by linarith only [p.support s _ hx])
  exact (p.convex.slope_mono_adjacent hx (p.mem _) xy lt).trans
    ((div_le_iff₀ (sub_pos.mpr lt)).mpr (by linarith only [p.support s _ hy]))

def cut (n : ℕ) := Icc (p.atSlope (-(n:ℝ)^3)) (p.atSlope ((n:ℝ)^3))

theorem ends (n : ℕ) : p.atSlope (-(n:ℝ)^3) ≤ p.atSlope ((n:ℝ)^3) :=
  p.mono (neg_le_self (by positivity))

theorem nested : Monotone p.cut := by
  intro n m h
  exact Icc_subset_Icc (p.mono (neg_le_neg (by gcongr))) (p.mono (by gcongr))

theorem compact (n : ℕ) : IsCompact (p.cut n) := isCompact_Icc

theorem interior_bound {D : ℝ} (n : ℕ) (d : 0 < D) (pk : 0 < k)
    (gap : (n:ℝ)^3 + D ≤ |t|) :
    ‖profileWave (p.cut n) p.φ k t‖ ≤ 2 / D := by
  have sub : p.cut n ⊆ p.domain := p.convex.1.ordConnected.out (p.mem _) (p.mem _)
  apply profile_bound p.measurable (p.ends n) d pk (p.convex.subset sub (convex_Icc _ _))
  rcases le_total 0 t with pt|nt
  · rw [abs_of_nonneg pt] at gap
    right
    intro x y l xy u
    exact (p.below (sub ⟨l,xy.le.trans u⟩) (sub ⟨l.trans xy.le,u⟩) xy u).trans
      (by linarith)
  · rw [abs_of_nonpos nt] at gap
    left
    intro x y l xy u
    exact le_trans (by linarith : t+D ≤ -(n:ℝ)^3)
      (p.above (sub ⟨l,xy.le.trans u⟩) (sub ⟨l.trans xy.le,u⟩) l xy)

theorem tail_bounds {D : ℝ} (hx : x ∈ p.domain) (hy : y ∈ p.domain)
    (l : x ≤ p.atSlope (-(n:ℝ)^3)) (r : p.atSlope ((n:ℝ)^3) ≤ y)
    (d : 0 < D) (pk : 0 < k) (gap : |t| + D ≤ (n:ℝ)^3) :
    ‖profileWave (Icc x (p.atSlope (-(n:ℝ)^3))) p.φ k t‖ ≤ 2 / D ∧
    ‖profileWave (Icc (p.atSlope ((n:ℝ)^3)) y) p.φ k t‖ ≤ 2 / D := by
  constructor
  · have H := p.convex.1.ordConnected.out hx (p.mem (-(n:ℝ)^3))
    apply profile_bound p.measurable l d pk (p.convex.subset H (convex_Icc _ _))
    right
    intro u v a uv b
    exact (p.below (H ⟨a,uv.le.trans b⟩) (H ⟨a.trans uv.le,b⟩) uv b).trans
      (by linarith [neg_le_abs t])
  · have H := p.convex.1.ordConnected.out (p.mem ((n:ℝ)^3)) hy
    apply profile_bound p.measurable r d pk (p.convex.subset H (convex_Icc _ _))
    left
    intro u v a uv b
    exact le_trans (by linarith [le_abs_self t] : t+D ≤ (n:ℝ)^3)
      (p.above (H ⟨a,uv.le.trans b⟩) (H ⟨a.trans uv.le,b⟩) a uv)

end SupportedPhase

end Matheron.Contact
