import CapLog

/-! Continuation of the signed logarithmic transform across the real
interval follows from absolute summability of the signed moments. -/

open MeasureTheory Set Filter Metric FormalMultilinearSeries
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron.SignedCaps
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S A B : Set E} {f g : E → ℝ}

private theorem analytic_series (a : ℕ → ℝ) (s : Summable a) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 1) ∧
      ∀ z ∈ ball (0:ℂ) 1, HasSum (fun n => (a n:ℂ) * z^n) (G z) := by
  let c (n : ℕ) := (a n : ℂ)
  let p := ofScalars ℂ c
  have rad : 1 ≤ p.radius := by
    have le := p.le_radius_of_summable_norm (r := 1) (by
      simpa only [p,c,ofScalars_norm,NNReal.coe_one,one_pow,mul_one,Complex.norm_real] using
        (summable_norm_iff.mpr s))
    simpa using le
  have h := p.hasFPowerSeriesOnBall (zero_lt_one.trans_le rad)
  have mem {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : z ∈ eball (0:ℂ) p.radius := by
    apply lt_of_lt_of_le _ rad
    rw [edist_dist,ENNReal.ofReal_lt_one]
    exact hz
  refine ⟨p.sum,fun z hz => h.analyticOnNhd z (mem hz),fun z hz => ?_⟩
  simpa only [p,c,zero_add,ofScalars_apply_eq,smul_eq_mul] using h.hasSum (mem hz)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem small_near (s : IsCompact S) (cf : Continuous f) :
    ∀ᶠ z : ℂ in 𝓝 0, ∀ x ∈ S, ‖z * (f x : ℂ)‖ ≤ 1/2 := by
  obtain ⟨R,bd⟩ := s.exists_bound_of_continuousOn cf.continuousOn
  have h : Continuous (fun z : ℂ => ‖z‖ * R) := by fun_prop
  filter_upwards [h.continuousAt.eventually (Iio_mem_nhds
    (show ‖(0:ℂ)‖ * R < 1/2 by norm_num))] with z hz x hx
  rw [norm_mul,Complex.norm_real]
  exact (mul_le_mul_of_nonneg_left (bd x hx) (norm_nonneg z)).trans (le_of_lt hz)

theorem log_boundary (a : IsCompact A) (b : IsCompact B) (cf : Continuous f)
    (cg : Continuous g) (pos : ∀ x, 0 < f x)
    (s : Summable (fun n => moment A f g n - moment B f g n))
    {r : ℝ} (pr : 0 < r) (hr : r < 1) :
    Tendsto (fun t : ℝ => (logInt A f g (↑r-↑t*Complex.I)).im -
      (logInt B f g (↑r-↑t*Complex.I)).im) (𝓝[>] 0) (𝓝 0) := by
  let c (n : ℕ) := (moment A f g n - moment B f g n) / (n:ℝ)
  have summ : Summable c := by
    apply Summable.of_norm_bounded (summable_norm_iff.mpr s)
    intro n
    by_cases zero : n = 0
    · simp [c,zero]
    unfold c
    rw [norm_div,Real.norm_natCast]
    exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero)
  obtain ⟨G,an,ser⟩ := analytic_series c summ
  let W := ball (0:ℂ) 1 ∩ lower
  have pc : IsPreconnected W :=
    ((convex_ball (0:ℂ) 1).inter (convex_halfSpace_lt Complex.imLm.isLinear 0)).isPreconnected
  let H := fun z => -logInt A f g z - -logInt B f g z
  have hol : AnalyticOnNhd ℂ H W :=
    ((hol_log a cf cg pos).neg.sub (hol_log b cf cg pos).neg).mono inter_subset_right
  have germ : ∀ᶠ z : ℂ in 𝓝 0, G z = H z := by
    filter_upwards [small_near a cf,small_near b cf,ball_mem_nhds (0:ℂ) zero_lt_one] with z h k hz
    refine (ser z hz).unique ?_
    simpa only [c,H,sub_div,Complex.ofReal_sub,sub_mul] using
      (small_log a cf cg h).sub (small_log b cf cg k)
  have eq : EqOn G H W := by
    obtain ⟨δ,p,sub⟩ := Metric.mem_nhds_iff.mp
      (inter_mem germ (ball_mem_nhds (0:ℂ) zero_lt_one))
    let z := -((δ/2:ℝ):ℂ)*Complex.I
    have hz : z ∈ ball (0:ℂ) δ := by
      simp only [z,mem_ball,dist_zero_right,norm_mul,norm_neg,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (half_pos p),Complex.norm_I,mul_one]
      linarith
    have zw : z ∈ W := ⟨(sub hz).2,by
      change z.im < 0
      simp [z,p]⟩
    exact (an.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq hol pc zw
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) (fun _ hx => (sub hx).1))
  have inr : (r:ℂ) ∈ ball (0:ℂ) 1 := by simpa [Real.norm_eq_abs,abs_of_pos pr] using hr
  have real : (G r).im = 0 := by
    have t := ser _ inr
    rw [← t.tsum_eq,Complex.im_tsum t.summable]
    simp [← Complex.ofReal_pow,← Complex.ofReal_mul]
  let Z (t : ℝ) : ℂ := ↑r-↑t*Complex.I
  have lim : Tendsto Z (𝓝[>] 0) (𝓝 (r:ℂ)) := by
    have ct : Continuous Z := by unfold Z; fun_prop
    simpa [Z] using ct.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have h := (Complex.continuous_im.continuousAt.tendsto.comp
    ((an _ inr).continuousAt.tendsto.comp lim)).neg
  rw [real,neg_zero] at h
  refine h.congr' ?_
  filter_upwards [lim.eventually (isOpen_ball.mem_nhds inr),self_mem_nhdsWithin] with t ht pt
  have tz : Z t ∈ lower := by
    change (Z t).im < 0
    simpa [Z] using (show 0 < t from pt)
  change -(G (Z t)).im = _
  rw [eq ⟨ht,tz⟩]
  simp only [H,Complex.sub_im,Complex.neg_im,Z]
  ring

end Matheron.SignedCaps
