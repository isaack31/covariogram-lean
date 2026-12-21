import RealReversal
import JetBound
import TiltSamples

/-! Uniform control along a real polynomial direction even as the
base point escapes. The degree on the other axis must be attained. -/

open Set MeasureTheory Filter Polynomial Matheron.Liu
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E₆ →L[ℝ] ℂ)
variable {f g : V → ℂ} {d e : ℕ} {u v : E₆}

def val (f : V → ℂ) (x : E₆) := (f (axis x)).re

theorem val_pos (sf : ShiftBound f) (x : E₆) : 0 < val f x := by
  obtain ⟨A,h,_⟩ := sf
  rw [val,h,Complex.ofReal_re]
  exact Real.exp_pos _

theorem val_shift (sf : ShiftBound f) (w : E₆) :
    ∃ B > (0:ℝ), ∀ x, val f (x+w) ≤ B * val f x := by
  obtain ⟨A,h,b⟩ := sf
  obtain ⟨C,c⟩ := b w
  refine ⟨Real.exp C,Real.exp_pos _,fun x => ?_⟩
  rw [add_comm,val,val,h,h,Complex.ofReal_re,Complex.ofReal_re,← Real.exp_add]
  exact Real.exp_le_exp.mpr (c x)

theorem slope_lower (sg : ShiftBound g) (along : Along g (axis u) e)
    (nz : lineJet g e (axis u) 0 ≠ 0) :
    ∃ c > (0:ℝ), ∀ᶠ t : ℝ in atTop, c * t^e ≤ val g (t • u) := by
  let R (s : ℝ) := reversedJet g (axis u) e s 0
  have pos : 0 < ‖R 0‖ := by
    rw [norm_pos_iff]
    unfold R
    rw [reversedJet_zero]
    exact mul_ne_zero (inv_ne_zero (by exact_mod_cast e.factorial_ne_zero)) nz
  have ct : Continuous R := by unfold R reversedJet revSum; fun_prop
  refine ⟨‖R 0‖/2,half_pos pos,?_⟩
  filter_upwards [((ct.norm.tendsto 0).comp tendsto_inv_atTop_zero).eventually
    (lt_mem_nhds (half_lt_self pos)),eventually_gt_atTop (0:ℝ)] with t ht pt
  have eq := congrArg norm (along.recover 0 pt.ne')
  obtain ⟨A,ax,_⟩ := sg
  rw [zero_add,axis_scale,ax,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg pt.le,
    Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at eq
  rw [val,ax,Complex.ofReal_re,← eq]
  exact mul_le_mul_of_nonneg_right (le_of_lt ht) (pow_nonneg pt.le _)


private theorem base_bound (sf : ShiftBound f) (sg : ShiftBound g)
    (gu : Along g (axis u) e) (nz : lineJet g e (axis u) 0 ≠ 0)
    {N : ℝ → ℝ} (pos : ∀ t, 0 < N t) {B : ℝ}
    (bd : ∀ t : ℝ, val f (t • u) * val g (t • u) ≤ B * N t)
    (w : E₆) {a : ℝ} (pa : 0 < a) :
    ∃ M : ℝ, ∀ᶠ t : ℝ in atTop, a * t^e / N t * val f (t • u+w) ≤ M := by
  obtain ⟨C,pC,up⟩ := val_shift sf w
  obtain ⟨c,pc,low⟩ := slope_lower sg gu nz
  refine ⟨a*C*B/c,?_⟩
  filter_upwards [low,eventually_gt_atTop (0:ℝ)] with t l pt
  have pn := pos t
  have l' : val f (t • u) * (c * t^e) ≤ B * N t :=
    (mul_le_mul_of_nonneg_left l (val_pos sf _).le).trans (bd t)
  refine (mul_le_mul_of_nonneg_left (up (t • u)) (by positivity : 0 ≤ a * t^e / N t)).trans ?_
  calc
    _ = a*C/(c*N t) * (val f (t • u) * (c * t^e)) := by field_simp
    _ ≤ a*C/(c*N t) * (B * N t) := mul_le_mul_of_nonneg_left l' (by positivity)
    _ = a*C*B/c := by field_simp

/-- Interpolate the reversed polynomial at fixed positive nodes. The
arguments for the two orientations then tend to the same point, zero.
Absolute values remove the parity sign since both factors are positive. -/
theorem opposite_limits (sf : ShiftBound f) (sg : ShiftBound g)
    (fv : Along f (axis v) d) (gu : Along g (axis u) e)
    (nz : lineJet g e (axis u) 0 ≠ 0) {N : ℝ → ℝ} (pos : ∀ t, 0 < N t)
    {B : ℝ} (bd : ∀ t : ℝ, val f (t • u) * val g (t • u) ≤ B * N t)
    (w : E₆) {a : ℝ} (pa : 0 < a) (U : Ultrafilter ℕ) (top : (U : Filter ℕ) ≤ atTop) :
    ∃ M : ℝ, ∀ r : ℝ, |r| = 1 → Tendsto (fun n : ℕ =>
      (a * (n:ℝ)^e / ((n:ℝ)^d * N n)) *
        val f ((n:ℝ) • u + (n:ℝ) • (r • v) + w)) U (𝓝 M) := by
  let P (n : ℕ) := realJet f (axis v) d (axis ((n:ℝ) • u + w))
  let R (n : ℕ) (s : ℝ) := a * (n:ℝ)^e / N n * (P n).eval s
  have poly (n : ℕ) : ∃ Q : ℝ[X], Q.natDegree ≤ d ∧ ∀ s, R n s = Q.eval s := by
    refine ⟨C (a * (n:ℝ)^e / N n) * P n,(natDegree_C_mul_le _ _).trans (realReverse_degree _ _),?_⟩
    intro s
    rw [eval_C_mul]
  have eval' (n : ℕ) {t : ℝ} (nt : t ≠ 0) :
      R n t⁻¹ = a * (n:ℝ)^e / N n * val f ((n:ℝ) • u + (w + t • v)) / t^d := by
    unfold R
    rw [eq_div_iff (pow_ne_zero _ nt),mul_assoc]
    congr 1
    rw [← add_assoc,val,map_add,← axis_scale]
    exact fv.real_eval _ nt
  have samp : Contact.SampleBound d R := by
    obtain ⟨s,sub,card⟩ := (Set.Ioi_infinite (0:ℝ)).exists_subset_card_eq (d+1)
    refine ⟨s,card,fun x hx => ?_⟩
    have px : 0 < x := sub hx
    obtain ⟨B,hB⟩ := base_bound sf sg gu nz pos bd (w + x⁻¹ • v) pa
    have pw := pow_pos (inv_pos.mpr px) d
    refine ⟨B / (x⁻¹)^d,?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hB,eventually_gt_atTop (0:ℕ)] with n hn pn
    have eq := eval' n (inv_ne_zero px.ne')
    rw [inv_inv] at eq
    have nn := pos (n:ℝ)
    have vp := val_pos sf ((n:ℝ) • u + (w + x⁻¹ • v))
    rw [eq,abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right hn pw.le
  obtain ⟨Q,_,lim⟩ := Contact.sample_moving samp poly U top
  refine ⟨|Q.eval 0|,fun r hr => ?_⟩
  have nr : r ≠ 0 := abs_ne_zero.mp (by rw [hr]; exact one_ne_zero)
  have esc : Tendsto (fun n : ℕ => ((n:ℝ)*r)⁻¹) U (𝓝 0) := by
    have t := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_natCast_atTop_atTop.mono_left top)).mul_const r⁻¹
    simpa only [Function.comp_def,zero_mul,mul_inv] using t
  refine (lim esc).abs.congr' ?_
  filter_upwards [(eventually_gt_atTop (0:ℕ)).filter_mono top] with n hn
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have vp := val_pos sf ((n:ℝ) • u + (w + ((n:ℝ)*r) • v))
  have nn := pos (n:ℝ)
  rw [eval' n (mul_ne_zero pn.ne' nr),abs_div,abs_of_pos (by positivity),abs_pow,
    abs_mul,abs_of_pos pn,hr,mul_one,smul_smul (n:ℝ) r,add_assoc,add_comm _ w]
  field_simp

end Matheron.DoubleTilt
