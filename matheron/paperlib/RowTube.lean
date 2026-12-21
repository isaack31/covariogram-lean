import LogSpeed

/-! A zero-free neighbourhood of the positive real ray gives
an exponential bound of arbitrarily small rate at each large
horizontal interpolation node. -/
open Set Filter Metric Polynomial Matheron.Liu
open scoped Topology Real
noncomputable section
namespace Matheron.Boundary
variable {P : ℂ → ℂ[X]} {d : ℕ}

def clearDiscs (P : ℂ → ℂ[X]) := ∀ R : ℝ, 0 < R →
  ∀ᶠ t : ℝ in atTop, ∀ z ∈ ball (t:ℂ) R, ∀ s : ℝ, t^2 ≤ s → (P z).eval (s:ℂ) ≠ 0

def backRow (P : ℂ → ℂ[X]) (d : ℕ) (s t : ℝ) (z : ℂ) : ℂ :=
  revSum (P z).coeff d (t/s) / (P z).coeff d

theorem backRow_at_one {s : ℝ} (ps : 0 < s) {z : ℂ} (deg : (P z).natDegree = d) :
    backRow P d s 1 z * (P z).coeff d * (s:ℂ)^d = (P z).eval (s:ℂ) := by
  by_cases zero : P z = 0
  · simp [backRow,zero]
  have live : (P z).coeff d ≠ 0 := by
    rw [← deg,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr zero
  rw [backRow,one_div,div_mul_cancel₀ _ live,revSum_recover _ _ ps.ne',eval_eq_sum_range,deg]

private theorem backRow_poly (P : ℂ → ℂ[X]) (d : ℕ) (s : ℝ) (z : ℂ) :
    ∃ p : ℂ[X], p.natDegree ≤ d ∧ ∀ t ∈ Icc (0:ℝ) 1, backRow P d s t z = p.eval (t:ℂ) := by
  refine ⟨∑ j ∈ Finset.range (d+1),
    C ((P z).coeff j * ((s:ℂ)⁻¹)^(d-j) / (P z).coeff d) * X^(d-j),?_,fun t _ => ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.sub_le _ _))
  simp only [backRow,revSum,Finset.sum_mul,eval_finsetSum,eval_C_mul,eval_pow,eval_X,
    Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv,mul_pow]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem backRow_ratio (deg : ∀ z, (P z).natDegree = d) (live : ∀ z, (P z).coeff d ≠ 0)
    (coef : ∀ j, Differentiable ℂ (fun z => (P z).coeff j))
    {A T R s : ℝ} (ha : 1 ≤ A) (at₀ : A ≤ T) (pr : 0 < R) (big : T^2 ≤ s)
    (off : ∀ t ≥ A, ∀ z ∈ ball (t:ℂ) (R+1), ∀ v : ℝ, t^2 ≤ v → (P z).eval (v:ℂ) ≠ 0) :
    ‖backRow P d s 1 T‖ ≤ ‖backRow P d s 1 A‖ *
      Real.exp ((Real.exp (2*((d+1:ℝ)*π)) / R) * ‖(T:ℂ)-(A:ℂ)‖) := by
  let S := Complex.ofReal '' Icc A T
  have cv : Convex ℝ S := (convex_Icc A T).linear_image Complex.ofRealCLM.toLinearMap
  have ps : 0 < s := lt_of_lt_of_le (sq_pos_of_pos ((zero_lt_one.trans_le ha).trans_le at₀)) big
  have cs (j) : Continuous (fun z => (P z).coeff j) := (coef j).continuous
  have tube (z) (hz : z ∈ S) : closedBall z R ⊆ thickening (R+1) S :=
    fun w hw => mem_thickening_iff.mpr ⟨z,hz,(mem_closedBall.mp hw).trans_lt (lt_add_one _)⟩
  refine disc_ratio isOpen_thickening (cv.thickening (R+1)) cv
    ⟨A,left_mem_Icc.mpr at₀,rfl⟩ ⟨T,right_mem_Icc.mpr at₀,rfl⟩ pr tube
    (F := backRow P d s) ?_ ?_ ?_ (fun z _ => backRow_poly _ _ _ z) ?_
  · apply Continuous.continuousOn
    unfold backRow revSum
    refine Continuous.div₀ ?_ ((cs d).comp continuous_snd) (fun p => live p.2)
    exact continuous_finsetSum _ fun j _ => ((cs j).comp continuous_snd).mul (by fun_prop)
  · intro t ht z hz
    obtain ⟨_,⟨x,hx,rfl⟩,close⟩ := mem_thickening_iff.mp hz
    by_cases zero : t = 0
    · rw [zero,backRow,zero_div,revSum_zero,div_self (live _)]
      exact one_ne_zero
    have pt := lt_of_le_of_ne ht.1 (Ne.symm zero)
    have h : x^2 ≤ s/t := by
      apply le_div_iff₀ pt |>.mpr
      exact (mul_le_of_le_one_right (sq_nonneg _) ht.2).trans
        ((pow_le_pow_left₀ (zero_le_one.trans (ha.trans hx.1)) hx.2 _).trans big)
    have nz := off x hx.1 z close _ h
    intro bad
    have cmp := backRow_at_one (P := P) (div_pos ps pt) (deg z)
    unfold backRow at bad
    rw [backRow,one_div,inv_div,bad,zero_mul,zero_mul] at cmp
    exact nz cmp.symm
  · intro z _
    rw [backRow,zero_div,revSum_zero,div_self (live _)]
  · intro z _
    unfold backRow revSum
    fun_prop (disch := exact live _)


theorem clearDiscs.node (clear : clearDiscs P) (deg : ∀ z, (P z).natDegree = d)
    (live : ∀ z, (P z).coeff d ≠ 0) (coef : ∀ j, Differentiable ℂ (fun z => (P z).coeff j))
    {ε : ℝ} (pe : 0 < ε) {k : ℝ} (hk : 1 ≤ k) :
    ∀ᶠ t : ℝ in atTop, ‖(P t).eval ((k*t^2:ℝ):ℂ)‖ ≤
      2 * Real.exp (ε*t) * ‖(P t).leadingCoeff‖ * (k*t^2)^d := by
  let R := Real.exp (2*((d+1:ℝ)*π)) / ε
  have pr : 0 < R := by unfold R; positivity
  obtain ⟨A,hA⟩ := eventually_atTop.mp ((clear (R+1) (by positivity)).and (eventually_ge_atTop 1))
  have ha := (hA A le_rfl).2
  have kp := zero_lt_one.trans_le hk
  let H (x : ℝ) := revSum (P A).coeff d x / (P A).coeff d
  have cont : Continuous H := by unfold H revSum; fun_prop
  have zero : H 0 = 1 := by unfold H; rw [revSum_zero,div_self (live _)]
  have inf : Tendsto (fun t : ℝ => k*t^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop kp
  have lim : Tendsto (fun t : ℝ => ‖backRow P d (k*t^2) 1 A‖) atTop (𝓝 1) := by
    simpa only [H,backRow,one_div,Function.comp_def,show revSum (P A).coeff d 0 /
      (P A).coeff d = 1 from zero,norm_one] using
      ((cont.tendsto 0).comp (tendsto_inv_atTop_zero.comp inf)).norm
  filter_upwards [eventually_ge_atTop A,lim.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))]
    with t ht small
  have pt := (zero_lt_one.trans_le ha).trans_le ht
  have ps : 0 < k*t^2 := by positivity
  have h := backRow_ratio deg live coef ha ht pr
    (le_mul_of_one_le_left (sq_nonneg t) hk) (fun u hu => (hA u hu).1)
  have cut : ‖backRow P d (k*t^2) 1 t‖ ≤ 2 * Real.exp (ε*t) := by
    refine h.trans (mul_le_mul small.le (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num))
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ht),
      show Real.exp (2*((d+1:ℝ)*π)) / R = ε by unfold R; field_simp]
    exact mul_le_mul_of_nonneg_left (sub_le_self t (zero_le_one.trans ha)) pe.le
  rw [← backRow_at_one ps (deg (t:ℂ)),norm_mul,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg ps.le,← coeff_natDegree,deg]
  gcongr

end Matheron.Boundary
