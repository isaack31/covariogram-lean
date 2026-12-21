import LogSpeed
import OriginAxes

/-! A polynomial row with no zeros on the real multiples of a
transverse frequency in a sector. Compare its constant and leading
coefficients without assuming that the degree is constant. -/
open Set Filter Metric Polynomial Matheron.Boundary
open scoped Topology Real ComplexConjugate
noncomputable section
namespace Matheron.Liu

def radialSector (z : ℂ) : Prop := 512*|z.im| < |z.re|

private theorem sector_strip :
    ∃ r : ℝ, 0 < r ∧ ∀ (x : ℝ), x ≠ 0 → ∀ w : ℂ, |w.im| < 2*r →
      radialSector (x * Complex.exp w) := by
  have nb : ∀ᶠ t : ℝ in 𝓝 0, 512*|Real.sin t| < |Real.cos t| :=
    (continuous_const.mul Real.continuous_sin.abs).continuousAt.eventually_lt
      Real.continuous_cos.abs.continuousAt (by simp)
  obtain ⟨s,ps,sub⟩ := Metric.mem_nhds_iff.mp nb
  refine ⟨s/2,by positivity,fun x hx w hw => ?_⟩
  have h : 512*|Real.sin w.im| < |Real.cos w.im| := sub
    (show w.im ∈ ball (0:ℝ) s by rw [mem_ball,dist_zero_right,Real.norm_eq_abs]; linarith)
  unfold radialSector
  simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    add_zero,sub_zero,Complex.exp_re,Complex.exp_im,abs_mul,Real.abs_exp]
  rw [mul_left_comm,mul_left_comm (512:ℝ)]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h (Real.exp_pos _)) (abs_pos.mpr hx)

variable {a : ℕ → ℂ → ℂ} {d : ℕ}

private def radialSum (a : ℕ → ℂ → ℂ) (d : ℕ) (u s : ℝ) (z : ℂ) :=
  ∑ j ∈ Finset.range (d+1), a j z * ((1-(s:ℂ))*z)^j * (u:ℂ)^(d-j)

private theorem radialSum_ne (avoid : ∀ z, radialSector z → ∀ t : ℝ,
      (∑ j ∈ Finset.range (d+1), a j z * ((t:ℂ)*z)^j) ≠ 0)
    {u : ℝ} (hu : 0 < u) (s : ℝ) {z : ℂ} (hz : radialSector z) :
    radialSum a d u s z ≠ 0 := by
  have nu := Complex.ofReal_ne_zero.mpr hu.ne'
  refine ne_of_eq_of_ne ?_ (mul_ne_zero (avoid z hz ((1-s)/u)) (pow_ne_zero d nu))
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,pow_sub₀ _ nu le,
    div_mul_eq_mul_div,div_pow]
  field_simp

private theorem path_poly (a : ℕ → ℂ → ℂ) (d : ℕ) (u : ℝ) (z : ℂ) :
    ∃ p : ℂ[X], p.natDegree ≤ d ∧ ∀ s ∈ Icc (0:ℝ) 1,
      radialSum a d u s z / radialSum a d u 0 z = p.eval (s:ℂ) := by
  refine ⟨∑ j ∈ Finset.range (d+1), C (a j z * z^j * (u:ℂ)^(d-j) / radialSum a d u 0 z) *
    (1-X)^j,?_,fun s _ => ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    have le : (1-X : ℂ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_pow]
    exact ((Nat.mul_le_mul_left j le).trans_eq (Nat.mul_one j)).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  simp only [radialSum,Finset.sum_div,eval_finsetSum,eval_C,eval_mul,eval_pow,eval_X,
    eval_sub,eval_one,mul_pow]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Uniform radial comparison. Even if the leading coefficient vanishes
at complex frequencies, the same power works for every real base point. -/
theorem relative_power_on_sector (an : ∀ j, Differentiable ℂ (a j))
    (avoid : ∀ z, radialSector z → ∀ t : ℝ,
      (∑ j ∈ Finset.range (d+1), a j z * ((t:ℂ)*z)^j) ≠ 0) :
    ∃ n : ℕ, ∀ (x : ℝ), x ≠ 0 → ∀ t : ℝ, 1 ≤ t →
      ‖a 0 ((x:ℂ)*t)‖ * ‖a d x‖ ≤ ‖a 0 x‖ * t^n * ‖a d ((x:ℂ)*t)‖ := by
  obtain ⟨r,pr,sector⟩ := sector_strip
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp (2*((d+1:ℝ)*π)) / r)
  refine ⟨m+d,fun x nx t ht => ?_⟩
  let S := Complex.ofReal '' (univ : Set ℝ)
  let U := thickening (2*r) S
  let g (w : ℂ) := (x:ℂ) * Complex.exp w
  have cv : Convex ℝ S := (convex_univ).linear_image Complex.ofRealCLM.toLinearMap
  have tube (z) (hz : z ∈ S) : closedBall z r ⊆ U :=
    fun w hw => mem_thickening_iff.mpr ⟨z,hz,(mem_closedBall.mp hw).trans_lt (by linarith)⟩
  have good (w : ℂ) (hw : w ∈ U) : radialSector (g w) := by
    obtain ⟨_,⟨u,_,rfl⟩,h⟩ := mem_thickening_iff.mp hw
    rw [dist_eq_norm] at h
    exact sector x nx w (by simpa using (Complex.abs_im_le_norm _).trans_lt h)
  have pt := lt_of_lt_of_le zero_lt_one ht
  have gv : g (Real.log t) = (x:ℂ)*t := by
    unfold g
    rw [← Complex.ofReal_exp,Real.exp_log pt]
  have gz : g 0 = (x:ℂ) := by simp [g]
  have pow : Real.exp ((Real.exp (2*((d+1:ℝ)*π)) / r) * ‖(Real.log t:ℂ)-0‖) ≤ t^m := by
    rw [sub_zero,Complex.norm_real,Real.norm_of_nonneg (Real.log_nonneg ht)]
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm.le (Real.log_nonneg ht))).trans_eq ?_
    rw [Real.exp_nat_mul,Real.exp_log pt]
  have lim (z : ℂ) : Tendsto (fun u : ℝ => ‖radialSum a d u 0 z‖) (𝓝[>] 0)
      (𝓝 ‖a d z * z^d‖) := by
    have c : Continuous (revSum (fun j => a j z * z^j) d) := by unfold revSum; fun_prop
    simpa only [radialSum,Complex.ofReal_zero,sub_zero,one_mul,revSum_zero] using!
      ((c.tendsto 0).mono_left nhdsWithin_le_nhds).norm
  suffices h : ‖a 0 ((x:ℂ)*t)‖ * ‖a d x * (x:ℂ)^d‖ ≤
      ‖a 0 x‖ * t^m * ‖a d ((x:ℂ)*t) * ((x:ℂ)*t)^d‖ by
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pt,mul_pow] at h
    have px := abs_pos.mpr nx
    rw [pow_add]
    apply (mul_le_mul_iff_left₀ (pow_pos px d)).mp
    convert h using 1 <;> ring
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (lim x))
    (tendsto_const_nhds.mul (lim ((x:ℂ)*t))) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have nz := radialSum_ne avoid (show 0 < u from hu)
  let F (s : ℝ) (w : ℂ) := radialSum a d u s (g w) / radialSum a d u 0 (g w)
  have last (z : ℂ) : radialSum a d u 1 z = a 0 z * (u:ℂ)^d := by
    unfold radialSum
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
    · simp
    intro j _ off
    simp [zero_pow off]
  have bound : ‖F 1 (Real.log t)‖ ≤ ‖F 1 0‖ *
      Real.exp ((Real.exp (2*((d+1:ℝ)*π)) / r) * ‖(Real.log t:ℂ)-0‖) := by
    refine disc_ratio isOpen_thickening (cv.thickening (2*r)) cv ⟨0,mem_univ _,Complex.ofReal_zero⟩
      ⟨Real.log t,mem_univ _,rfl⟩ pr tube (F := F) (d := d) ?_
      (fun s _ w hw => div_ne_zero (nz s (good w hw)) (nz 0 (good w hw)))
      (fun w hw => div_self (nz 0 (good w hw))) (fun w _ => path_poly _ _ _ _) ?_
    · have ac (j) := (an j).continuous
      have cg : Continuous g := by unfold g; fun_prop
      refine ContinuousOn.div ?_ ?_ (fun p hp => nz 0 (good p.2 hp.2))
      all_goals
        apply Continuous.continuousOn
        unfold radialSum
        exact continuous_finsetSum _ fun j _ => by fun_prop
    · intro w hw
      have dg : Differentiable ℂ g := by unfold g; fun_prop
      refine DifferentiableAt.div ?_ ?_ (nz 0 (good w hw))
      all_goals unfold radialSum; fun_prop
  have bd := bound.trans (mul_le_mul_of_nonneg_left pow (norm_nonneg _))
  have pos (w : ℂ) (hw : w ∈ S) : 0 < ‖radialSum a d u 0 (g w)‖ :=
    norm_pos_iff.mpr (nz 0 (good w (tube w hw (mem_closedBall_self pr.le))))
  have hx := pos 0 ⟨0,mem_univ _,Complex.ofReal_zero⟩
  have hy := pos (Real.log t) ⟨Real.log t,mem_univ _,rfl⟩
  have pu : 0 < ‖(u:ℂ)‖ := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt hu))
  simp only [F,last,norm_div,norm_mul,norm_pow] at bd
  field_simp at bd
  rw [gv,gz] at bd
  simpa only [mul_assoc,mul_left_comm,mul_comm] using bd

/-- Use a horizontal strip after the exponential change of variable.
A bound for the logarithmic derivative on this strip costs one fixed
power of the original radial parameter. -/
theorem power_on_sector (live : ∀ z, a d z ≠ 0)
    (an : ∀ j, Differentiable ℂ (a j))
    (top : ∀ x : ℝ, ‖a d x‖ = ‖a d 0‖)
    (avoid : ∀ z, radialSector z → ∀ t : ℝ,
      (∑ j ∈ Finset.range (d+1), a j z * ((t:ℂ)*z)^j) ≠ 0) :
    ∃ n : ℕ, ∀ (x : ℝ), x ≠ 0 → ∀ t : ℝ, 1 ≤ t →
      ‖a 0 ((x:ℂ)*t)‖ ≤ ‖a 0 x‖ * t^n := by
  obtain ⟨n,h⟩ := relative_power_on_sector an avoid
  refine ⟨n,fun x nx t ht => ?_⟩
  have bd := h x nx t ht
  rw [← Complex.ofReal_mul,top,top] at bd
  rw [← Complex.ofReal_mul]
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr (live 0))).mp bd

end Matheron.Liu
