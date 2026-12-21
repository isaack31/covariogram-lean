import TiltCap

/-! Successive support faces at two real scales. If the first
parameter dominates the second quadratically, a cap of fixed depth
concentrates in the second coordinate. Neither face need be a point. -/
open Set MeasureTheory Filter Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron.Liu
local notation "Y" => EuclideanSpace ℝ (Fin 4)
variable {S : Set Y}

private theorem next_height (h : Body S) (u v : Y) {ε : ℝ} (pe : 0 < ε) :
    ∃ x ∈ S, ∃ δ > 0, (∀ y ∈ S, ⟪u,y⟫ ≤ ⟪u,x⟫) ∧
      ∀ y ∈ S, ⟪u,x⟫ - ⟪u,y⟫ < δ → ⟪v,y⟫ - ⟪v,x⟫ ≤ ε := by
  obtain ⟨p,hp,top⟩ := h.compact.exists_isMaxOn (h.full.mono interior_subset)
    (innerSL ℝ u).continuous.continuousOn
  have K : IsCompact {y ∈ S | ⟪u,y⟫ = ⟪u,p⟫} :=
    h.compact.inter_right (isClosed_eq (innerSL ℝ u).continuous continuous_const)
  obtain ⟨x,⟨hx,hp'⟩,best⟩ := K.exists_isMaxOn ⟨p,hp,rfl⟩ (innerSL ℝ v).continuous.continuousOn
  have maxu (y) (hy : y ∈ S) : ⟪u,y⟫ ≤ ⟪u,x⟫ := by rw [hp']; exact top hy
  let B := {y ∈ S | ⟪v,x⟫ + ε ≤ ⟪v,y⟫}
  by_cases ne : B.Nonempty
  · have kb : IsCompact B := h.compact.inter_right (isClosed_le continuous_const (innerSL ℝ v).continuous)
    obtain ⟨z,⟨hz,high⟩,mz⟩ := kb.exists_isMaxOn ne (innerSL ℝ u).continuous.continuousOn
    have low : ⟪u,z⟫ < ⟪u,x⟫ := by
      refine lt_of_le_of_ne (maxu z hz) fun eq => ?_
      have le : ⟪v,z⟫ ≤ ⟪v,x⟫ := best (show z ∈ {y ∈ S | ⟪u,y⟫ = ⟪u,p⟫} from ⟨hz,eq.trans hp'⟩)
      linarith only [pe,high,le]
    refine ⟨x,hx,_,sub_pos.mpr low,maxu,fun y hy near => ?_⟩
    by_contra! big
    have cmp : ⟪u,y⟫ ≤ ⟪u,z⟫ := mz (show y ∈ B from ⟨hy,by linarith only [big]⟩)
    linarith only [cmp,near]
  refine ⟨x,hx,1,zero_lt_one,maxu,fun y hy _ => ?_⟩
  by_contra! big
  exact ne ⟨y,hy,by linarith only [big]⟩

private theorem close_values {t r s δ ε M a b : ℝ}
    (T : 512 < t) (pr : 0 < r) (rr : r ≤ 2*t) (ss : t^2 ≤ s)
    (pd : 0 < δ) (pm : 0 ≤ M) (far : (1+2*M)/δ < t) (big : 512 < r*ε)
    (ma : 0 ≤ a) (mb : b ≤ M) (near : a < δ → b ≤ ε)
    (gap : s*a-r*b ≤ 512) : |b| ≤ ε := by
  have ps := (sq_nonneg t).trans ss
  refine abs_le.mpr ⟨?_,near ?_⟩
  · apply le_of_mul_le_mul_left _ pr
    linarith only [mul_nonneg ps ma,gap,big]
  by_contra! low
  have cmp := mul_le_mul ss low pd.le ps
  have cmp' := mul_le_mul_of_nonneg_right rr pm
  have pt : 0 < t := by linarith only [T]
  have lt := mul_lt_mul_of_pos_left ((div_lt_iff₀ pd).mp far) pt
  nlinarith only [cmp,cmp',T,lt,gap,mul_le_mul_of_nonneg_left mb pr.le]

theorem double_tilt_ne (h : Body S) (u v : Y) {R : ℝ} (pr : 0 < R) :
    ∀ᶠ t : ℝ in atTop, ∀ z ∈ ball (t:ℂ) R, ∀ s : ℝ, t^2 ≤ s →
      (∫ y in S, Complex.exp ((s:ℂ) * (⟪u,y⟫:ℂ) + z * (⟪v,y⟫:ℂ))) ≠ 0 := by
  let ε := (1/4) / R
  have pe : 0 < ε := by unfold ε; positivity
  obtain ⟨x,hx,δ,pd,ma,near⟩ := next_height h u v pe
  obtain ⟨M,bd⟩ := h.compact.exists_bound_of_continuousOn
    (show Continuous (fun y : Y => ⟪v,y⟫ - ⟪v,x⟫) by fun_prop).continuousOn
  filter_upwards [eventually_gt_atTop (512:ℝ),eventually_gt_atTop (R+512/ε),
    eventually_gt_atTop ((1+2*|M|)/δ)] with t ht ht' far z hz s hs
  have sm : ‖z-(t:ℂ)‖ < R := by rwa [← dist_eq_norm,← mem_ball]
  have b := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt sm)
  have im := (Complex.abs_im_le_norm _).trans_lt sm
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at im
  simp only [Complex.sub_re,Complex.ofReal_re] at b
  have big : 512 < z.re * ε := (div_lt_iff₀ pe).mp (by linarith only [ht',b.1])
  have pz : 0 < z.re := by nlinarith only [big,pe]
  let w := s • u + z.re • v
  have form (y : Y) : ⟪w,y⟫ = s * ⟪u,y⟫ + z.re * ⟪v,y⟫ := by
    unfold w
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  refine tilt_cap_ne h w _ (by fun_prop) (fun y => by simp [form]) (z.im * ⟪v,x⟫) ?_
  intro y hy cap
  have top := h.le_support 0 w hx
  rw [sub_zero] at top
  change ⟪w,x⟫ ≤ h.support 0 w at top
  unfold Caps.depth at cap
  rw [form] at top cap
  have close := close_values ht pz (by linarith only [ht',b.2,div_pos (by norm_num : (0:ℝ)<512) pe])
    hs pd (abs_nonneg _) far big (sub_nonneg.mpr (ma y hy))
    (show ⟪v,y⟫ - ⟪v,x⟫ ≤ |M| from (le_abs_self _).trans ((bd y hy).trans (le_abs_self _)))
    (near y hy) (by linarith only [top,cap])
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,zero_add]
  rw [← mul_sub,abs_mul,abs_sub_comm]
  exact (mul_le_mul im.le close (abs_nonneg _) pr.le).trans_eq (mul_div_cancel₀ _ pr.ne')

end Matheron.Liu
