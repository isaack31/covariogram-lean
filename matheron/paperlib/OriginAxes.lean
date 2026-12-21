import ConePolynomial
import MovingSector
import TwoDirections

/-! For a selected factor on a horizontal direction it is enough to
work on one line with an arbitrary real centre. The shift bound
transfers its degree to all parallel lines. -/
open Set Filter Polynomial
open scoped Topology RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Matheron.Liu

private theorem poly_bound (P : ℂ[X]) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖P.eval (x:ℂ)‖ ≤ C * ‖1 + (-x) * Complex.I‖ ^ P.natDegree := by
  let S := Finset.range (P.natDegree+1)
  let A := ∑ k ∈ S, ‖P.coeff k‖
  have h : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨A+1,by linarith,fun x => ?_⟩
  let z : ℂ := 1 + (-x) * Complex.I
  have one : 1 ≤ ‖z‖ := by simpa [z] using Complex.re_le_norm z
  have le : ‖(x:ℂ)‖ ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
  rw [eval_eq_sum_range' (Nat.lt_succ_self _)]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (show A ≤ A+1 by linarith) (pow_nonneg (norm_nonneg z) _)))
  unfold A
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) le k).trans
    (pow_le_pow_right₀ one (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))) (norm_nonneg _)

private theorem line_rate {h : ℂ → ℂ} {d : ℕ} {C : ℝ}
    (c : 0 < C) (axis : ∀ x : ℝ, ‖h x‖ ≤ C * ‖1 + (-x) * Complex.I‖^d)
    (low : ∃ L > (0:ℝ), ∀ᶠ t : ℝ in atTop, L ≤ ‖h t‖)
    (pos : ∀ t : ℝ, h t ≠ 0) :
    Tendsto (fun t : ℝ => Real.log ‖h t‖ / t) atTop (𝓝 0) := by
  obtain ⟨L,hL,lower⟩ := low
  have upper : Tendsto (fun t : ℝ => (Real.log (C*2^d) + d*Real.log t)/t)
      atTop (𝓝 0) := by
    have e := (tendsto_const_nhds (x := Real.log (C*2^d)) |>.div_atTop
      (tendsto_id (α := ℝ) (x := atTop))).add
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (d:ℝ))
    simpa only [id_eq,mul_zero,add_zero,add_div,mul_div_assoc] using e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_const_nhds (x := Real.log L)).div_atTop (tendsto_id (x := atTop))) upper ?_ ?_
  · filter_upwards [lower,eventually_gt_atTop (0:ℝ)] with t ht pt
    exact div_le_div_of_nonneg_right (Real.log_le_log hL ht) pt.le
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have pt := lt_of_lt_of_le zero_lt_one ht
  have le : ‖1 + (-t) * Complex.I‖ ≤ 2*t := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_one,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos pt,Complex.norm_I,mul_one]
    linarith
  apply div_le_div_of_nonneg_right _ pt.le
  have b := Real.log_le_log (norm_pos_iff.mpr (pos t)) ((axis t).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) le d) c.le))
  rwa [mul_pow,← mul_assoc,Real.log_mul (by positivity) (pow_ne_zero _ pt.ne'),
    Real.log_pow t] at b

theorem scaled_rate {h : ℂ → ℂ} {d : ℕ} {C : ℝ} (c : 0 < C)
    (bound : ∀ t : ℝ, ‖h t‖ ≤ C * ‖1 + (-t) * Complex.I‖^d)
    (x : ℝ) (low : ∃ L > (0:ℝ), ∀ᶠ t : ℝ in atTop, L ≤ ‖h ((t:ℂ)*x)‖)
    (pos : ∀ t : ℝ, h ((t:ℂ)*x) ≠ 0) :
    Tendsto (fun t : ℝ => Real.log ‖h ((t:ℂ)*x)‖ / t) atTop (𝓝 0) := by
  have sz (t : ℝ) : ‖1 + (-(↑(t*x):ℂ)) * Complex.I‖ ≤ (1+|x|)*‖1 + (-t) * Complex.I‖ := by
    have u₁ := Complex.re_le_norm (1 + (-t) * Complex.I)
    have u₂ := Complex.abs_im_le_norm (1 + (-t) * Complex.I)
    simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_im,Complex.neg_im,Complex.one_im,Complex.add_im,Complex.mul_im,
      Complex.neg_re,Complex.ofReal_re,mul_zero,mul_one,neg_zero,sub_zero,
      add_zero,zero_add,abs_neg] at u₁ u₂
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul,Complex.norm_I,mul_one,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,add_mul,one_mul,mul_comm |t|]
    exact add_le_add u₁ (mul_le_mul_of_nonneg_left u₂ (abs_nonneg x))
  refine line_rate (h := fun z => h (z*x)) (d := d)
    (mul_pos c (pow_pos (by positivity : 0 < 1+|x|) d)) ?_ low pos
  intro t
  rw [← Complex.ofReal_mul]
  refine (bound _).trans ?_
  rw [mul_assoc C,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (sz t) _) c.le

local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {f : V → ℂ} {K L : Set E} {a : C(E,ℝ)} {u v p : E} {P : ℂ[X]}

private theorem shifted_bound {b : E} (sb : ShiftBound f) (onAxis : ∀ z : ℂ, f (axis b + z • axis u) = P.eval z)
    (v : E) :
    ∃ C : ℝ, 0 < C ∧ (∀ t : ℝ, ‖f (axis v + (t:ℂ) • axis u)‖ ≤
      C * ‖1 + (-t) * Complex.I‖^P.natDegree) ∧
    ∀ x : ℝ, x ≠ 0 → Tendsto (fun t : ℝ =>
      Real.log ‖f (axis v + ((t:ℂ) * x) • axis u)‖ / t) atTop (𝓝 0) := by
  obtain ⟨A,ax,inc⟩ := sb
  have real (t : ℝ) : Real.exp (A (b+t • u)) = ‖P.eval (t:ℂ)‖ := by
    rw [← onAxis,axis_scale,← map_add,ax,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  have val (t : ℝ) : ‖f (axis v + (t:ℂ) • axis u)‖ = Real.exp (A (v+t • u)) := by
    rw [axis_scale,← map_add,ax,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  obtain ⟨D,hd⟩ := inc (v-b)
  obtain ⟨M,hm⟩ := inc (b-v)
  obtain ⟨C,c,up⟩ := poly_bound P
  have bound (t : ℝ) : ‖f (axis v + (t:ℂ) • axis u)‖ ≤
      Real.exp D * C * ‖1 + (-t) * Complex.I‖^P.natDegree := by
    rw [val,mul_assoc]
    have step := hd (b+t • u)
    rw [← add_assoc,sub_add_cancel] at step
    refine le_trans (Real.exp_le_exp.mpr step) ?_
    rw [Real.exp_add,real]
    exact mul_le_mul_of_nonneg_left (up t) (Real.exp_pos _).le
  refine ⟨_,mul_pos (Real.exp_pos _) c,bound,fun x hx => ?_⟩
  let G (z : ℂ) := f (axis v + (z*x) • axis u)
  have ex (t : ℝ) : ‖G t‖ = Real.exp (A (v+(t*x) • u)) := by
    unfold G
    rw [← Complex.ofReal_mul,val]
  have small : ∃ l > (0:ℝ), ∀ᶠ t : ℝ in atTop, l ≤ ‖P.eval (↑(t*x):ℂ)‖ := by
    by_cases h : 0 < P.degree
    · have goes : Tendsto (fun t : ℝ => ‖(↑(t*x):ℂ)‖) atTop atTop := by
        simp only [Complex.norm_real,norm_mul]
        exact Tendsto.atTop_mul_const (norm_pos_iff.mpr hx) tendsto_norm_atTop_atTop
      exact ⟨1,zero_lt_one,(P.tendsto_norm_atTop h goes).eventually (eventually_ge_atTop 1)⟩
    · have eq := Polynomial.eq_C_of_degree_le_zero (le_of_not_gt h)
      refine ⟨_,Real.exp_pos (A (b+(0:ℝ) • u)),Eventually.of_forall fun t => ?_⟩
      rw [real,eq,eval_C,eval_C]
  obtain ⟨l,pl,hl⟩ := small
  have low : ∃ L > (0:ℝ), ∀ᶠ t : ℝ in atTop, L ≤ ‖G t‖ := by
    refine ⟨l / Real.exp M,div_pos pl (Real.exp_pos _),?_⟩
    filter_upwards [hl] with t ht
    rw [ex,div_le_iff₀ (Real.exp_pos _),mul_comm,← Real.exp_add]
    rw [← real] at ht
    apply ht.trans
    have h := hm (v+(t*x) • u)
    rwa [← add_assoc,sub_add_cancel,← Real.exp_le_exp] at h
  exact scaled_rate (h := fun z => f (axis v + z • axis u)) (mul_pos (Real.exp_pos D) c)
    bound x low (fun t => norm_pos_iff.mp (by change 0 < ‖G t‖; rw [ex]; exact Real.exp_pos _))

/-- For a divisor with bounded real increments, the exact degree on
one real translate is a bound on all complex translates. -/
theorem along_translate {b : E} (hK : Body K) (ht : FiniteType f) (an : AnalyticOnNhd ℂ f univ)
    (herm : ∀ z, f (bar z) = conj (f z)) (sb : ShiftBound f)
    (div : ∀ z, f z = 0 → exponentialTransform K z = 0)
    (onAxis : ∀ z : ℂ, f (axis b + z • axis u) = P.eval z) : Along f (axis u) P.natDegree := by
  intro v t
  refine line_expansion an (fun n hn => ?_) t
  have ja := analytic_lineJet an n (axis u)
  have near : ∀ᶠ w in 𝓝 (0:V), lineJet f n (axis u) w = 0 := by
    apply real_slice_identity (by ext1 x; simp [bar_apply]) (ja 0 (mem_univ _))
    filter_upwards [small_tilt hK] with w hw fixed
    let l := Complex.reCLM.comp w
    let y := (InnerProductSpace.toDual ℝ E).symm l
    have eq : w = axis y := by
      ext1 z
      change w z = (⟪(InnerProductSpace.toDual ℝ E).symm l,z⟫ : ℂ)
      rw [InnerProductSpace.toDual_symm_apply]
      exact (real_form fixed z).symm
    rw [eq] at hw ⊢
    let H (z : ℂ) := f (axis y + z • axis u)
    have dh : Differentiable ℂ H := by
      have df : Differentiable ℂ f := fun z => (an z (mem_univ _)).differentiableAt
      exact df.comp (by fun_prop : Differentiable ℂ (fun z : ℂ => axis y + z • axis u))
    have sym (z : ℂ) : H (conj z) = conj (H z) := by
      have path : bar (axis y + z • axis u) = axis y + conj z • axis u := by
        ext1 x
        change conj ((⟪y,x⟫ : ℂ) + z * (⟪u,x⟫ : ℂ)) = (⟪y,x⟫ : ℂ) + conj z * (⟪u,x⟫ : ℂ)
        simp
      unfold H
      rw [← herm,path]
    obtain ⟨A,R,ha,hr,bound⟩ := ht
    have growth (z : ℂ) : ‖H z‖ ≤ (A+1) * Real.exp (R*‖axis y‖) *
        Real.exp (R*‖axis u‖*‖z‖) := by
      rw [mul_assoc,← Real.exp_add]
      refine (bound _).trans (mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_)
        (Real.exp_pos _).le (by linarith))
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hr).trans ?_
      rw [norm_smul]
      exact le_of_eq (by ring)
    have cone (z : ℂ) (hz : H z = 0) : |z.re| ≤ 512*|z.im| :=
      (sector_six hK (axis y) u z (fun x hx => (hw x hx).trans (by norm_num)) (div _ hz)).1
    obtain ⟨C,c,bd,lim⟩ := shifted_bound sb onAxis y
    obtain ⟨B,hB,e⟩ := polynomial_in_cone (d := P.natDegree) dh sym
      (mul_pos (by linarith) (Real.exp_pos _)) (mul_nonneg hr (norm_nonneg _)) c.le
      growth bd cone lim
    change iteratedDeriv n H 0 = 0
    simp only [e,polynomial_jet,Polynomial.iterate_derivative_eq_zero (hB.trans_lt hn),
      Polynomial.eval_zero]
  have localEq : lineJet f n (axis u) =ᶠ[𝓝 0] fun _ => 0 := near
  exact congrFun (ja.eq_of_eventuallyEq analyticOnNhd_const localEq) v

theorem along_origin (hK : Body K) (ht : FiniteType f) (an : AnalyticOnNhd ℂ f univ)
    (herm : ∀ z, f (bar z) = conj (f z)) (sb : ShiftBound f)
    (div : ∀ z, f z = 0 → exponentialTransform K z = 0)
    (onAxis : ∀ z : ℂ, f (z • axis u) = P.eval z) : Along f (axis u) P.natDegree :=
  along_translate (b := 0) hK ht an herm sb div (by simpa only [map_zero,zero_add] using onAxis)

def FiniteAxis (K L : Set E) (u : E) : Prop :=
  Set.Finite {z : ℂ | exponentialTransform K (z • axis u) = 0 ∧
    exponentialTransform L (-(z • axis u)) = 0}

def OriginAxes (K L : Set E) (a : C(E,ℝ)) : Prop :=
  ∃ u ∈ (directions (summand a))ᗮ, ∃ w ∈ (directions (summand a))ᗮ,
    (∀ l ∈ horizontal a, ∃ s t : ℂ, l = s • axis u + t • axis w) ∧
      FiniteAxis K L u ∧ FiniteAxis K L w

variable {k : ℕ → ℕ}

theorem factor_along_translate {b : E} (finite : Set.Finite {z : ℂ | f (axis b + z • axis u) = 0})
    (hK : Body K) (hu : u ∈ (directions (summand a))ᗮ) (hp : p ∈ summand a)
    (ht : FiniteType f) (an : AnalyticOnNhd ℂ f univ)
    (herm : ∀ z, f (bar z) = conj (f z)) (sb : ShiftBound f)
    (hk : StrictMono k) (growth : CenteredGrowth f k a)
    (kill : ∀ z, f z = 0 → exponentialTransform K z = 0) :
    ∃ n, Along (recentered f p) (axis u) n := by
  have fin : Set.Finite {z : ℂ | recentered f p (axis b + z • axis u) = 0} := by
    exact finite.subset fun z hz => (mul_eq_zero.mp hz).resolve_right (Complex.exp_ne_zero _)
  obtain ⟨Q,e⟩ := centered_polynomial ht an herm sb hk growth hp b hu fin
  refine ⟨_,along_translate hK (ht.recenter p) (analytic_recentered an p) ?_ (sb.recenter p)
    (fun z h => kill z ((mul_eq_zero.mp h).resolve_right (Complex.exp_ne_zero _))) e⟩
  intro z
  rw [recentered,recentered,herm,bar_apply,map_mul,← Complex.exp_conj,map_neg]

theorem factor_axis_along (finite : Set.Finite {z : ℂ | f (z • axis u) = 0})
    (hK : Body K) (hu : u ∈ (directions (summand a))ᗮ) (hp : p ∈ summand a)
    (ht : FiniteType f) (an : AnalyticOnNhd ℂ f univ)
    (herm : ∀ z, f (bar z) = conj (f z)) (sb : ShiftBound f)
    (hk : StrictMono k) (growth : CenteredGrowth f k a)
    (kill : ∀ z, f z = 0 → exponentialTransform K z = 0) :
    ∃ n, Along (recentered f p) (axis u) n := by
  apply factor_along_translate (b := 0) _ hK hu hp ht an herm sb hk growth kill
  simpa only [map_zero,zero_add] using finite

theorem FiniteAxis.along {u : E} (finite : FiniteAxis K L u) (hK : Body K)
    (hu : u ∈ (directions (summand a))ᗮ) (hp : p ∈ summand a)
    (ht : FiniteType f) (an : AnalyticOnNhd ℂ f univ)
    (herm : ∀ z, f (bar z) = conj (f z)) (sb : ShiftBound f)
    (hk : StrictMono k) (growth : CenteredGrowth f k a)
    (share : ∀ z, f z = 0 → exponentialTransform K z = 0 ∧ exponentialTransform L (-z) = 0) :
    ∃ n, Along (recentered f p) (axis u) n :=
  factor_axis_along (finite.subset fun _ hz => share _ hz) hK hu hp ht an herm sb hk growth
    (fun z hz => (share z hz).1)

theorem OriginAxes.expansion (test : OriginAxes K L a)
    (hK : Body K) (hp : p ∈ summand a) (ht : FiniteType f) (an : AnalyticOnNhd ℂ f univ)
    (herm : ∀ z, f (bar z) = conj (f z)) (sb : ShiftBound f)
    (hk : StrictMono k) (growth : CenteredGrowth f k a)
    (share : ∀ z, f z = 0 → exponentialTransform K z = 0 ∧ exponentialTransform L (-z) = 0) :
    UniformExpansion (recentered f p) (horizontal a) := by
  obtain ⟨u,hu,w,hw,span,l,r⟩ := test
  obtain ⟨_,i⟩ := l.along hK hu hp ht an herm sb hk growth share
  obtain ⟨_,j⟩ := r.along hK hw hp ht an herm sb hk growth share
  exact expansion_of_two (analytic_recentered an p) i j span

end Matheron.Liu
