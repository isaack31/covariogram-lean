import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith

/-! A polynomial bound on the real axis propagates to the plane
if an entire function of exponential type has subexponential growth
on two oblique rays just above the axis and is real on the axis. -/
open Set Filter Complex Metric
open scoped Topology Real ComplexConjugate
noncomputable section
namespace Matheron.Liu

private def turn (θ : ℝ) := Complex.exp (θ * I)

private theorem turn_re (θ : ℝ) : (turn θ).re = Real.cos θ := by
  simp [turn,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]

private theorem strip_bound {F : ℂ → ℂ} {A B θ : ℝ}
    (d : DiffContOnCl ℂ F {z | 0 < z.re}) (a : 0 ≤ A) (b : 0 ≤ B)
    (growth : ∀ z, 0 ≤ z.re → ‖F z‖ ≤ A * Real.exp (B * ‖z‖))
    (p : 0 < θ) (q : θ < π/2)
    (edge : ∀ y : ℝ, y = θ ∨ y = -θ → ∀ᶠ t : ℝ in atTop, ‖F (t * turn y)‖ ≤ 1) :
    IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ => ‖F x‖) := by
  have pos (y : ℝ) (h : -θ ≤ y ∧ y ≤ θ) : 0 < Real.cos y :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1],by linarith [h.2]⟩
  have side (y : ℝ) (h : y = θ ∨ y = -θ) :
      ∃ M, ∀ z : ℂ, z.im = y → ‖F (Complex.exp z)‖ ≤ M := by
    obtain ⟨s,hs⟩ := eventually_atTop.1 (edge y h)
    refine ⟨max 1 (A * Real.exp (B*s)),fun z hz => ?_⟩
    by_cases large : s ≤ Real.exp z.re
    · have eq : Complex.exp z = (Real.exp z.re : ℂ) * turn y := by
        rw [turn,Complex.ofReal_exp,← Complex.exp_add,← hz,Complex.re_add_im]
      rw [eq]
      exact (hs _ large).trans (le_max_left _ _)
    have pc := pos y (by rcases h with rfl|rfl <;> constructor <;> linarith)
    refine le_trans (growth _ (by rw [Complex.exp_re,hz]; exact
      (mul_pos (Real.exp_pos _) pc).le)) (le_trans ?_ (le_max_right _ _))
    rw [Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_ge large) b)) a
  obtain ⟨M,hm⟩ := side (-θ) (.inr rfl)
  obtain ⟨N,hn⟩ := side θ (.inl rfl)
  let S := Complex.im ⁻¹' Ioo (-θ) θ
  have maps : MapsTo Complex.exp S {z | 0 < z.re} := by
    intro w hw
    change 0 < (Complex.exp w).re
    rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos _) (pos _ ⟨hw.1.le,hw.2.le⟩)
  have diff := d.comp (Complex.differentiable_exp.diffContOnCl (s := S)) maps
  refine ⟨max M N,?_⟩
  change ∀ᶠ x : ℝ in atTop, ‖F x‖ ≤ max M N
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have est : ‖(F ∘ Complex.exp) (Real.log x)‖ ≤ max M N := by
    refine PhragmenLindelof.horizontal_strip diff
      ⟨1,(lt_div_iff₀ (by linarith : 0 < θ - -θ)).mpr (by linarith),B,?_⟩
      (fun z hz => (hm z hz).trans (le_max_left _ _))
      (fun z hz => (hn z hz).trans (le_max_right _ _)) (by simp [p.le]) (by simp [p.le])
    apply Asymptotics.IsBigO.of_bound A
    filter_upwards [eventually_inf_principal.mpr
      (Eventually.of_forall fun z (h : z ∈ S) => h)] with z hz
    refine (growth (Complex.exp z) (le_of_lt (maps hz))).trans ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,one_mul,Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_abs_self _)) b)) a
  simpa only [Function.comp_apply,← Complex.ofReal_exp,Real.exp_log hx] using est

private theorem half_bound {h : ℂ → ℂ} {A B C θ : ℝ} {d : ℕ}
    (dh : Differentiable ℂ h) (a : 0 ≤ A) (b : 0 ≤ B)
    (growth : ∀ z, ‖h z‖ ≤ A * Real.exp (B * ‖z‖))
    (axis : ∀ x : ℝ, ‖h x‖ ≤ C * ‖1 + (-x) * I‖^d)
    (p : 0 < θ) (q : θ < π/2)
    (edge : ∀ y : ℝ, y = θ ∨ y = -θ → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t : ℝ in atTop, ‖h (t * (turn y * I))‖ ≤ Real.exp (t*ε))
    {z : ℂ} (hz : 0 ≤ z.re) : ‖h (z*I)‖ ≤ C * ‖1+z‖^d := by
  have size (w : ℂ) (hw : 0 ≤ w.re) : 1 ≤ ‖1+w‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    simp [hw]
  have nz (w : ℂ) (hw : 0 ≤ w.re) : (1+w)^d ≠ 0 :=
    pow_ne_zero _ (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (size _ hw)))
  let F (ε : ℝ) (w : ℂ) := h (w * I) / (1+w)^d * Complex.exp (-(ε:ℂ)*w)
  have estimate : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖F ε z‖ ≤ C := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    have dd (w : ℂ) (hw : 0 ≤ w.re) : DifferentiableAt ℂ (F ε) w := by
      exact (((dh _).comp w (differentiableAt_id.mul_const I)).div
        (by fun_prop : DifferentiableAt ℂ (fun u : ℂ => (1+u)^d) w)
        (nz w hw)).mul (by fun_prop)
    have diff : DiffContOnCl ℂ (F ε) {w | 0 < w.re} := by
      refine ⟨fun w hw => (dd w (le_of_lt hw)).differentiableWithinAt,fun w hw => ?_⟩
      have inc : closure {w : ℂ | 0 < w.re} ⊆ {w | 0 ≤ w.re} :=
        closure_minimal (fun u h => show 0 ≤ u.re from (show 0 < u.re from h).le) (isClosed_le continuous_const Complex.continuous_re)
      exact (dd w (inc hw)).continuousAt.continuousWithinAt
    have bound (w : ℂ) (hw : 0 ≤ w.re) :
        ‖F ε w‖ ≤ ‖h (w * I)‖ * Real.exp (-ε*w.re) := by
      simp only [F,norm_mul,norm_div,norm_pow,Complex.norm_exp,Complex.mul_re,Complex.neg_re,
        Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
      exact mul_le_mul_of_nonneg_right (div_le_self (norm_nonneg _) (one_le_pow₀ (size w hw)))
        (Real.exp_pos _).le
    have fg (w : ℂ) (hw : 0 ≤ w.re) : ‖F ε w‖ ≤ A * Real.exp (B*‖w‖) := by
      have le := growth (w*I)
      rw [norm_mul,Complex.norm_I,mul_one] at le
      exact (bound w hw).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) hw))).trans le)
    refine PhragmenLindelof.right_half_plane_of_bounded_on_real diff
      ⟨1,by norm_num,B,?_⟩ (strip_bound diff a b fg p q ?_) ?_ hz
    · apply Asymptotics.IsBigO.of_bound A
      rw [eventually_inf_principal]
      refine Eventually.of_forall fun w hw => ?_
      rw [Real.rpow_one,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact fg w (le_of_lt hw)
    · intro y hy
      have co : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo (by
        rcases hy with rfl|rfl <;> constructor <;> linarith)
      filter_upwards [edge y hy _ (mul_pos hε co),eventually_ge_atTop (0:ℝ)] with t ht pt
      have re : ((t:ℂ) * turn y).re = t * Real.cos y := by simp [turn_re]
      refine (bound _ (by rw [re]; exact mul_nonneg pt co.le)).trans ?_
      rw [re,mul_assoc]
      refine (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add,show t * (ε * Real.cos y) + -ε * (t * Real.cos y) = 0 by ring,
        Real.exp_zero]
    · intro x
      have zero : ((x:ℂ)*I).re = 0 := by simp
      simp only [F,norm_mul,norm_div,norm_pow,Complex.norm_exp,Complex.mul_re,Complex.neg_re,
        Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,neg_zero,zero_mul,sub_zero,zero,
        mul_zero,Real.exp_zero,mul_one]
      apply (div_le_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one (size _ zero.ge)) _)).mpr
      rw [mul_assoc,Complex.I_mul_I, mul_neg_one,← Complex.ofReal_neg]
      simpa using axis (-x)
  have le : ‖F 0 z‖ ≤ C := le_of_tendsto
    ((show Continuous (fun ε => ‖F ε z‖) by unfold F; fun_prop).continuousWithinAt.tendsto) estimate
  simp [F] at le
  exact (div_le_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one (size _ hz)) _)).mp le


/-- The oblique estimates are needed only near the two unit real
directions. The bound on the real axis fixes the degree. -/
theorem polynomial_of_oblique {h : ℂ → ℂ} {A B C δ : ℝ} {d : ℕ}
    (dh : Differentiable ℂ h) (sym : ∀ z, h (conj z) = conj (h z))
    (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 ≤ C)
    (growth : ∀ z, ‖h z‖ ≤ A * Real.exp (B * ‖z‖))
    (axis : ∀ x : ℝ, ‖h x‖ ≤ C * ‖1 + (-x) * I‖^d)
    (rad : 0 < δ)
    (rays : ∀ w : ℂ, (w ∈ ball (1:ℂ) δ ∨ w ∈ ball (-1:ℂ) δ) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ‖h (t * w)‖ ≤ Real.exp (t*ε)) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ d ∧ h = P.eval := by
  have ct : Continuous (fun t : ℝ => turn t * I) := by unfold turn; fun_prop
  have cp := ct.continuousAt (x := π/2)
  have cm := (ct.comp (continuous_neg : Continuous (fun t : ℝ => -t))).continuousAt (x := π/2)
  have eq : turn (π/2) * I = -1 := by
    simp [turn,Complex.exp_pi_div_two_mul_I]
  have en : turn (-(π/2)) * I = 1 := by
    simp [turn,neg_mul,Complex.exp_neg,Complex.exp_pi_div_two_mul_I]
  have good : ∀ᶠ t in 𝓝 (π/2 : ℝ), 0 < t ∧ turn t * I ∈ ball (-1:ℂ) δ ∧
      turn (-t) * I ∈ ball (1:ℂ) δ := by
    rw [← eq,← en]
    exact (eventually_gt_nhds (by positivity)).and
      ((cp.eventually (ball_mem_nhds _ rad)).and (cm.eventually (ball_mem_nhds _ rad)))
  obtain ⟨θ,⟨hθ,hp,hn⟩,hq⟩ := ((good.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := π/2) (s := Iio (π/2 : ℝ)))).exists
  have plane (z : ℂ) (hz : 0 ≤ z.re) : ‖h (z*I)‖ ≤ C * ‖1+z‖^d := by
    refine half_bound dh a b growth axis hθ hq ?_ hz
    intro y hy
    apply rays
    rcases hy with rfl|rfl
    · exact .inr hp
    · exact .inl hn
  apply dh.exists_eq_polynomial_eval_of_isBigO_pow
  apply Asymptotics.IsBigO.of_bound (C * 2^d)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (1:ℝ))] with z hz
  have half (w : ℂ) (hw : 0 ≤ w.im) (sz : ‖w‖ = ‖z‖) : ‖h w‖ ≤ C*2^d*‖z^d‖ := by
    have le := plane (w * -I) (by simpa using hw)
    rw [mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,mul_one] at le
    refine le.trans ?_
    rw [norm_pow,mul_assoc,← mul_pow]
    apply mul_le_mul_of_nonneg_left _ c
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul,norm_neg,Complex.norm_I,mul_one,sz,two_mul]
    exact add_le_add_left hz _
  rcases le_total 0 z.im with up|down
  · exact half z up rfl
  · simpa only [sym,Complex.norm_conj] using
      half (conj z) (by simpa using down) (Complex.norm_conj z)

end Matheron.Liu
