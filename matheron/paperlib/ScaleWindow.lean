import AngularPatch
import AngularRadius

/-! A good radius persists at nearby centres, allowing fixed changes
of the upper and lower comparison constants. No atomlessness is needed. -/
open Set MeasureTheory Metric Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]

theorem GoodScale.nearby {u : X} {K R s : ℝ} (hk : 1 ≤ K) (hr : 2 ≤ R)
    (g : GoodScale μ K (2*R) u s) : ∀ᶠ y in 𝓝 u, GoodScale μ (512*K) R y s := by
  obtain ⟨r,l,p,e,lo,hi,up,dn⟩ := g
  have el : l = Real.exp (-s) / r := (eq_div_iff p.ne').mpr ((mul_comm _ _).trans e)
  subst l
  have pr : 0 < R := by linarith
  have ph := Real.exp_pos (-s)
  have mass := (div_pos ph p).trans_le (hi.trans (measureReal_mono (subset_univ _)))
  filter_upwards [ball_mem_nhds u (show 0 < r/(4*R) by positivity)] with y hy
  obtain ⟨ρ,q,a,b⟩ := balanced_radius μ mass y ph
  have gap := radius_dist μ ph q p a b lo hi
  rw [Real.dist_eq,abs_le] at gap
  have near := (lt_div_iff₀ (by positivity)).mp (mem_ball.mp hy)
  have d := dist_nonneg (x := y) (y := u)
  have small : 4*dist y u < r := by nlinarith
  have cost (x y : ℝ) (px : 0 < x) (py : 0 < y) (h : y ≤ 2*x) :
      Real.exp (-s)/x ≤ 2*(Real.exp (-s)/y) := by
    rw [← mul_div_assoc, div_le_div_iff₀ px py]
    linarith only [mul_le_mul_of_nonneg_left h ph.le]
  refine ⟨ρ,_,q,mul_div_cancel₀ _ q.ne',a,b,?_,?_⟩
  · intro U hu
    have room : ρ + dist y u ≤ 2*r := by linarith [gap.2]
    have sub : ball y (U*ρ) ⊆ ball u (2*U*r) := by
      intro z hz
      apply mem_ball.mpr
      apply (dist_triangle z y u).trans_lt
      linarith only [mem_ball.mp hz, mul_le_mul_of_nonneg_left room (show 0 ≤ U by linarith),
        mul_le_mul_of_nonneg_right (show 1 ≤ U by linarith) d]
    apply ((measureReal_mono sub).trans (up (2*U) (by linarith))).trans
    linarith only [mul_le_mul_of_nonneg_left (cost r ρ p q (by linarith [gap.2]))
      (show 0 ≤ K*U^8 by positivity)]
  · have room : r/(2*R) + dist y u ≤ ρ/R := by
      field_simp
      linarith [gap.1]
    have sub : ball u (r/(2*R)) ⊆ ball y (ρ/R) := by
      intro z hz
      apply mem_ball.mpr
      apply (dist_triangle z u y).trans_lt
      rw [dist_comm u y]
      linarith only [mem_ball.mp hz,room]
    apply le_trans _ (dn.trans (measureReal_mono sub))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (cost ρ r q p (by linarith [gap.1]))
      (show 0 ≤ K*R^8 by positivity)]

end Matheron.Contact
