import TiltZeros

/-! Recover the top jets in both directions from the cross product.
The only cancelled factors are the nonzero dilation and factorial. -/
open Set Filter Matheron.Liu
open scoped Topology
noncomputable section
namespace Matheron.DoubleTilt.Peaks
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {K L : Set E} {f g : V → ℂ} {m : V} {d : ℕ}

theorem product (left : ∀ z, exponentialTransform K z = f z * g z)
    (right : ∀ z, exponentialTransform L z = f z * g (-z)) (p q : E) (z : V) :
    recentered (exponentialTransform K) (p+q) z * recentered g q (-z) =
      recentered (exponentialTransform L) (p + -q) z * recentered g q z := by
  simp only [recentered,left,right,map_add,map_neg,_root_.neg_apply,
    neg_add,neg_neg,Complex.exp_add]
  ring

/-- Cross multiplication also covers directions in which the nominal
leading coefficient vanishes. -/
theorem leading_cross (an : AnalyticOnNhd ℂ g univ) (e : Along g m d)
    {A B : ℝ → ℂ} {a b : ℂ} (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b))
    (v : V) (eq : ∀ t : ℝ, A t * g (-(v+(t:ℂ) • m)) = B t * g (v+(t:ℂ) • m)) :
    a * ((-1:ℂ)^d * lineJet g d m (-v)) = b * lineJet g d m v := by
  have pos := ((reversedJet_continuous an m d).tendsto (0,v)).comp
    (tendsto_inv_atTop_zero.prodMk_nhds (tendsto_const_nhds (x := v)))
  have inv : Tendsto (fun t : ℝ => (-t)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_neg,neg_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have neg := ((reversedJet_continuous an m d).tendsto (0,-v)).comp
    (inv.prodMk_nhds (tendsto_const_nhds (x := -v)))
  have same := tendsto_nhds_unique_of_eventuallyEq
    (ha.mul (neg.const_mul ((-1:ℂ)^d))) (hb.mul pos) (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      change A t * ((-1:ℂ)^d * reversedJet g m d (-t)⁻¹ (-v)) =
        B t * reversedJet g m d t⁻¹ v
      have nt : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      apply mul_right_cancel₀ (pow_ne_zero d nt)
      rw [mul_assoc,mul_assoc (B t),e.recover v ht.ne',
        mul_comm ((-1:ℂ)^d),mul_assoc,← mul_pow,neg_one_mul,← Complex.ofReal_neg,
        e.recover (-v) (neg_ne_zero.mpr ht.ne'),Complex.ofReal_neg]
      have minus : (-(t:ℂ)) • m = -((t:ℂ) • m) := by
        ext1 y
        exact neg_mul (t:ℂ) (m y)
      rw [minus,← neg_add]
      exact eq t)
  change a * ((-1:ℂ)^d * reversedJet g m d 0 (-v)) = b * reversedJet g m d 0 v at same
  rw [reversedJet_zero,reversedJet_zero] at same
  have nz : (d.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero d
  apply mul_left_cancel₀ (inv_ne_zero nz)
  linear_combination same

end Matheron.DoubleTilt.Peaks
