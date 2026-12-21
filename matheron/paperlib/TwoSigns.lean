import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The two signs of the large parameter eliminate the first-order
term of the row. The column has a fixed degree, so bounds at finitely
many fixed tilts control the relative area gain near the contact.
Here x is the reciprocal of the first tilt. -/
open Filter Polynomial Set
open scoped Topology
noncomputable section
namespace Matheron.Boundary

private theorem eval_cont (P : ℝ[X]) : Continuous (fun x => P.eval x) := by
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_self P.natDegree)]
  fun_prop

private theorem nodes_bound (P : ℝ → ℝ[X]) {d : ℕ} (deg : ∀ t, (P t).natDegree ≤ d)
    (point : ∀ x : ℝ, 0 < x → ∃ M : ℝ, ∀ᶠ t in atTop, |(P t).eval x| ≤ M) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ᶠ t in atTop, (P t).eval x ≤ B := by
  let I := Finset.range (d+1)
  let r (i : ℕ) := (i:ℝ)+1
  have inj : InjOn r I := fun i _ j _ e => Nat.cast_injective (add_right_cancel e : (i:ℝ) = j)
  have size (t) : (P t).degree < ↑I.card := by
    refine degree_le_natDegree.trans_lt ?_
    rw [show I.card = d+1 from Finset.card_range _]
    exact_mod_cast Nat.lt_succ_of_le (deg t)
  choose M hM using fun i : ℕ => point (r i) (by unfold r; positivity)
  let b (x : ℝ) := ∑ i ∈ I, M i * |(Lagrange.basis I r i).eval x|
  have cb : Continuous b :=
    continuous_finsetSum I fun i _ =>
      continuous_const.mul (eval_cont (Lagrange.basis I r i)).abs
  refine ⟨|b 0|+1,by positivity,?_⟩
  have lt : b 0 < |b 0|+1 := by linarith only [le_abs_self (b 0)]
  filter_upwards [((cb.tendsto 0).eventually (gt_mem_nhds lt)).filter_mono
    nhdsWithin_le_nhds] with x hx
  filter_upwards [(eventually_all_finset I).mpr (fun i _ => hM i)] with t ht
  have eq := congrArg (eval x) (Lagrange.eq_interpolate inj (size t))
  simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C] at eq
  rw [eq]
  refine le_trans ?_ hx.le
  exact Finset.sum_le_sum fun i hi => (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right (ht i hi) (abs_nonneg _)))

private theorem slope_eval (P : ℝ[X]) (s : ℝ) :
    Tendsto (fun t : ℝ => t * (P.eval (s*t⁻¹) - P.eval 0)) atTop
      (𝓝 (s * P.divX.eval 0)) := by
  have c : Continuous (fun x : ℝ => s * P.divX.eval (s*x)) :=
    continuous_const.mul ((eval_cont P.divX).comp (continuous_const.mul continuous_id))
  have lim := (c.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  simp only [Function.comp_def,mul_zero] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have eq := congrArg (eval (s*t⁻¹)) (divX_mul_X_add P)
  simp only [eval_add,eval_mul,eval_X,eval_C,coeff_zero_eq_eval_zero] at eq
  rw [← eq,add_sub_cancel_right]
  field_simp

private theorem column_limit {P : ℝ[X]} (p : 0 < P.eval 0)
    {S : ℝ → ℝ} {a s C : ℝ}
    (bd : ∀ᶠ t : ℝ in atTop, t * (P.eval (s*t⁻¹) * S t - P.eval 0*a) ∈ Icc 0 C) :
    Tendsto (fun t => t * (P.eval (s*t⁻¹)-P.eval 0) * S t)
      atTop (𝓝 (s * P.divX.eval 0 * a)) := by
  have lim : Tendsto (fun t : ℝ => P.eval (s*t⁻¹)) atTop (𝓝 (P.eval 0)) := by
    have c : Continuous (fun x : ℝ => P.eval (s*x)) :=
      (eval_cont P).comp (continuous_const.mul continuous_id)
    simpa only [Function.comp_def,mul_zero] using
      (c.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have small : Tendsto (fun t => P.eval (s*t⁻¹)*S t-P.eval 0*a) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const C
    rw [zero_mul] at h
    refine squeeze_zero' ?_ ?_ h
    · filter_upwards [bd,eventually_gt_atTop (0:ℝ)] with t b pt
      exact nonneg_of_mul_nonneg_right b.1 pt
    filter_upwards [bd,eventually_gt_atTop (0:ℝ)] with t b pt
    exact (le_inv_mul_iff₀ pt).mpr b.2
  have prod := small.add_const (P.eval 0*a)
  simp only [sub_add_cancel,zero_add] at prod
  have val := prod.div lim p.ne'
  rw [mul_div_cancel_left₀ _ p.ne'] at val
  refine (slope_eval P s).mul (val.congr' ?_)
  filter_upwards [lim.eventually_ne p.ne'] with t ht
  exact mul_div_cancel_left₀ _ ht

/-- A fixed-degree column and a positive limiting column at zero
exclude arbitrarily large relative first-order gains at both signs.
The absolute first-order bounds need only hold at each fixed tilt. -/
theorem no_two_sign_gain (R S : ℝ → ℝ[X]) (V : ℝ[X]) {d : ℕ}
    (deg : ∀ t, (S t).natDegree ≤ d) (degV : V.natDegree ≤ d)
    (pos : ∀ x : ℝ, 0 < x → 0 < (R x).eval 0) (pv : 0 < V.eval 0)
    (H : ℝ → ℝ → ℝ) (a : ℝ → ℝ)
    (row : ∀ x : ℝ, 0 < x → ∀ᶠ t : ℝ in atTop, ∀ s ∈ ({1,-1} : Set ℝ),
      H x (s*t) = (R x).eval (s*t⁻¹) * (S (s*t)).eval x)
    (col : ∀ x : ℝ, 0 < x → a x = (R x).eval 0 * V.eval x)
    (bd : ∀ x : ℝ, 0 < x → ∃ B, ∀ᶠ t : ℝ in atTop,
      t * (H x t - a x) ∈ Icc 0 B ∧ t * (H x (-t) - a x) ∈ Icc 0 B)
    (gain : ∀ M : ℝ, 0 < M → ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ᶠ t : ℝ in atTop,
      M * a x ≤ t * (H x t + H x (-t) - 2*a x)) : False := by
  let D (t : ℝ) := C t * (S t + S (-t) - C 2 * V)
  have size (t) : (D t).natDegree ≤ d :=
    (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_add_le _ _).trans (max_le (deg t) (deg (-t))))
        ((natDegree_C_mul_le _ _).trans degV)))
  let err (x t : ℝ) := t * (H x t + H x (-t) - 2*a x) - (R x).eval 0 * (D t).eval x
  have limit (x : ℝ) (px : 0 < x) : Tendsto (err x) atTop (𝓝 0) := by
    obtain ⟨B,hB⟩ := bd x px
    have slopes (s : ℝ) (hs : s ∈ ({1,-1} : Set ℝ)) :
        Tendsto (fun t : ℝ => t * ((R x).eval (s*t⁻¹)-(R x).eval 0) * (S (s*t)).eval x)
          atTop (𝓝 (s * (R x).divX.eval 0 * V.eval x)) := by
      refine column_limit (pos x px) (C := B) ?_
      filter_upwards [hB,row x px] with t bt rt
      rw [← rt s hs,← col x px]
      rcases hs with e | e
      · rw [show s = 1 from e,one_mul]
        exact bt.1
      rw [show s = -1 from e,neg_one_mul]
      exact bt.2
    have both := (slopes 1 (by simp)).add (slopes (-1) (by simp))
    rw [show 1 * (R x).divX.eval 0 * V.eval x +
      -1 * (R x).divX.eval 0 * V.eval x = 0 by ring] at both
    refine both.congr' ?_
    filter_upwards [row x px] with t rt
    have plus := rt 1 (by simp)
    have minus := rt (-1) (by simp)
    simp only [one_mul,neg_one_mul] at plus minus
    simp only [err,D,eval_mul,eval_C,eval_add,eval_sub,one_mul,neg_one_mul,plus,minus,col x px]
    ring
  have point (x : ℝ) (px : 0 < x) : ∃ M, ∀ᶠ t in atTop, |(D t).eval x| ≤ M := by
    obtain ⟨B,hB⟩ := bd x px
    refine ⟨(2*B+1)/(R x).eval 0,?_⟩
    filter_upwards [hB,(limit x px).abs.eventually
      (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with t bt et
    rw [le_div_iff₀ (pos x px)]
    rw [mul_comm,← abs_of_pos (pos x px),← abs_mul]
    unfold err at et
    have e := abs_lt.mp et
    rcases bt with ⟨⟨a₁,a₂⟩,⟨a₃,a₄⟩⟩
    exact abs_le.mpr ⟨by linarith only [a₁,a₂,a₃,a₄,e.1,e.2],by linarith only [a₁,a₂,a₃,a₄,e.1,e.2]⟩
  obtain ⟨B,pB,near⟩ := nodes_bound D size point
  have cv : Continuous (fun x => V.eval x) := eval_cont V
  have large := ((cv.tendsto 0).eventually (lt_mem_nhds (half_lt_self pv))).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  let M := 4*B/V.eval 0
  have pm : 0 < M := by unfold M; positivity
  have px0 : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,px,hx,lx,gx⟩ := (px0.and
    (near.and (large.and (gain M pm)))).exists
  have rx := pos x px
  obtain ⟨t,up,lo,small⟩ := (hx.and (gx.and ((limit x px).eventually
    (gt_mem_nhds (mul_pos rx pB))))).exists
  have two : 2*B < M * V.eval x := by
    have id : M * (V.eval 0 / 2) = 2*B := by unfold M; field_simp; ring
    exact id ▸ mul_lt_mul_of_pos_left lx pm
  unfold err at small
  rw [col x px] at lo small
  linarith only [mul_lt_mul_of_pos_left two rx,lo,small,mul_le_mul_of_nonneg_left up rx.le]

end Matheron.Boundary
