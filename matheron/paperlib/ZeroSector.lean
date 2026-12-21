import CapContraction
import PhaseIncrement
import DualFourier

/-! A sector bound for zeros in a small complex tube around any real
direction. No regularity of the support point or section profile is used. -/
open MeasureTheory Set Matheron.Contact.Oscillation
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron.Liu

private theorem cone_point {a b d : ℝ} {e : ℂ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (he : ‖e‖ ≤ 1/4) :
    a/2 * Real.exp (-a*d) ≤ a * (((Real.exp (-a*d):ℂ) *
      (Complex.exp e * E (b*d))).re) + 4*|b| * Real.exp (-(a/2)*d) := by
  let q := Complex.exp e * E (b*d)
  have dl : ‖E (b*d) - 1‖ ≤ 2*|b| * d := by
    have h := E_lipschitz 0 (b*d)
    rw [show E 0 = 1 by simp [E],sub_zero,abs_mul,abs_of_nonneg hd,← mul_assoc] at h
    exact h
  have bd : ‖q - 1‖ ≤ 1/2 + 2*|b| * d := by
    rw [show q - 1 = (Complex.exp e - 1)*E (b*d) + (E (b*d)-1) by unfold q; ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ dl)
    rw [norm_mul,norm_E,mul_one]
    exact (Complex.norm_exp_sub_one_le (he.trans (by norm_num))).trans (by linarith)
  have br : 1/2 - 2*|b| * d ≤ q.re := by
    have m := (Complex.abs_re_le_norm (q-1)).trans bd
    rw [Complex.sub_re,Complex.one_re] at m
    linarith [(abs_le.mp m).1]
  have est : a*d*Real.exp (-a*d) ≤ 2*Real.exp (-(a/2)*d) := by
    calc
      _ ≤ 2 * Real.exp (a*d/2) * Real.exp (-a*d) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (a*d/2)]
      _ = _ := by rw [mul_assoc,← Real.exp_add]; ring_nf
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  unfold q at br
  linarith only [mul_le_mul_of_nonneg_left br (mul_nonneg ha (Real.exp_pos (-a*d)).le),
    mul_le_mul_of_nonneg_left est (abs_nonneg b)]

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {K : Set X}

private theorem cone_positive (hK : Body K) (u : X) (w : ℂ)
    (v : X →L[ℝ] ℂ) (ha : 0 ≤ w.re) (small : ∀ x ∈ K, ‖v x‖ ≤ 1/4)
    (hz : exponentialTransform K (w • axis u + v) = 0) :
    w.re ≤ 8 * 2 ^ Module.finrank ℝ X * |w.im| := by
  let k := Caps.kernel hK u
  let G (x : X) := (k w.re x : ℂ) * (Complex.exp (v x) * E (w.im * Caps.depth hK u x))
  have ik (s : ℝ) : IntegrableOn (k s) K volume :=
    (Caps.continuous hK u s).continuousOn.integrableOn_compact hK.compact
  have ig : IntegrableOn G K volume := (show Continuous G by
    unfold G k Caps.kernel Caps.depth E; fun_prop).continuousOn.integrableOn_compact hK.compact
  have gz : (∫ x in K, G x) = 0 := by
    calc
      _ = Complex.exp (-w * (hK.support 0 u:ℂ)) * exponentialTransform K (w • axis u + v) := by
        rw [exponentialTransform,← integral_const_mul]
        apply setIntegral_congr_fun hK.compact.measurableSet
        intro x _
        change G x = Complex.exp (-w * (hK.support 0 u:ℂ)) *
          Complex.exp (w * (⟪u,x⟫:ℂ) + v x)
        unfold G k Caps.kernel Caps.depth E
        rw [Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
        congr 1
        push_cast
        conv_rhs => rw [← Complex.re_add_im w]
        ring
      _ = _ := by rw [hz,mul_zero]
  have rz : (∫ x in K, (G x).re) = 0 := (integral_re ig).trans (congrArg Complex.re gz)
  have ir : IntegrableOn (fun x => (G x).re) K volume := ig.re
  have bound : (∫ x in K, w.re/2 * k w.re x) ≤
      ∫ x in K, w.re * (G x).re + 4*|w.im| * k (w.re/2) x := by
    apply setIntegral_mono_on ((ik _).const_mul _) ((ir.const_mul _).add
      ((ik _).const_mul _)) hK.compact.measurableSet
    intro x hx
    exact cone_point (b := w.im) ha (Caps.depth_nonneg hK u hx) (small x hx)
  rw [integral_add (ir.const_mul w.re) ((ik (w.re/2)).const_mul (4*|w.im|)),
    integral_const_mul,integral_const_mul,integral_const_mul,rz,mul_zero,zero_add] at bound
  have pos : 0 < ∫ x in K, k w.re x := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) (ik w.re)).mpr
    change 0 < (volume.restrict K) (Function.support (k w.re))
    rw [show Function.support (k w.re) = univ from
      eq_univ_of_forall fun _ => (Real.exp_pos _).ne',Measure.restrict_apply_univ]
    exact (isOpen_interior.measure_pos volume hK.full).trans_le (measure_mono interior_subset)
  have dbl := Caps.doubling hK u (w.re/2)
  rw [show 2*(w.re/2) = w.re by ring] at dbl
  unfold k at bound pos
  apply le_of_mul_le_mul_right _ pos
  linarith only [bound,mul_le_mul_of_nonneg_left dbl (abs_nonneg w.im)]

theorem zero_sector (hK : Body K) (u : X) (w : ℂ)
    (v : X →L[ℝ] ℂ) (small : ∀ x ∈ K, ‖v x‖ ≤ 1/4)
    (hz : exponentialTransform K (v + w • axis u) = 0) :
    |w.re| ≤ 8 * 2 ^ Module.finrank ℝ X * |w.im| := by
  rw [add_comm] at hz
  rcases le_total 0 w.re with h|h
  · rw [abs_of_nonneg h]
    exact cone_positive hK u w v h small hz
  · have hh := cone_positive hK (-u) (-w) v (neg_nonneg.mpr h) small
      (by simpa only [map_neg,neg_smul,smul_neg,neg_neg] using hz)
    rw [abs_of_nonpos h]
    simpa only [Complex.neg_re,Complex.neg_im,abs_neg] using hh

end Matheron.Liu
