import SupportBound
import SupportEnds

/-! Coercivity at a zero of a symmetric planar section. The interval
and all constants are chosen before the perturbing body. -/
open Set MeasureTheory Filter Real
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Profile
local notation "P" => ℝ × ℝ
variable {C : Set P} {r : ℝ}

private theorem Width.choose_window (k : Width C 1) (ns : sin r ≠ 0)
    (escape : ¬ ∀ᵐ t : ℝ, cos (r*(1-absc C t)) = 1 ∨ cos (r*(1+absc C t)) = 1) :
    ∃ M ≥ (0:ℝ), (0 < ∫ t in Icc (-M) M, spread r (absc C t)) ∧
      (∀ t < -M, sin r ^ 2 ≤ 1 - cos (r*(1-absc C t))) ∧
      (∀ t > M, sin r ^ 2 ≤ 1 - cos (r*(1+absc C t))) := by
  have gap : sin r ^ 2 < 1 - cos (r*(1+1)) := by
    rw [one_add_one_eq_two,mul_comm r,cos_two_mul']
    linarith only [sin_sq_add_cos_sq r,sq_pos_of_ne_zero ns]
  have l : Continuous (fun x : ℝ => 1 - cos (r*(1-x))) := by fun_prop
  have h : Continuous (fun x : ℝ => 1 - cos (r*(1+x))) := by fun_prop
  have a : sin r ^ 2 < 1 - cos (r*(1-(-1))) := by rwa [sub_neg_eq_add]
  obtain ⟨A,low⟩ := eventually_atBot.mp
    ((l.continuousAt.tendsto.comp k.left_limit).eventually (lt_mem_nhds a))
  obtain ⟨B,high⟩ := eventually_atTop.mp
    ((h.continuousAt.tendsto.comp k.right_limit).eventually (lt_mem_nhds gap))
  obtain ⟨M,large,mass⟩ := k.spread_mass r escape (max 0 (max (-A) B))
  obtain ⟨pos,ab⟩ := max_le_iff.mp large
  obtain ⟨p,q⟩ := max_le_iff.mp ab
  exact ⟨M,pos,mass,fun t ht => (low t (by linarith only [ht,p])).le,
    fun t ht => (high t (q.trans ht.le)).le⟩

private theorem small_width (r : ℝ) (ns : sin r ≠ 0) :
    ∃ η > (0:ℝ), ∀ δ : ℝ, 0 ≤ δ → δ < η →
      r*δ ≤ (1-|cos r|)/4 ∧ sin r ^ 2 / 8 ≤ sin r * sin (r*(1+δ)) := by
  have v := sq_pos_of_ne_zero ns
  have p : |cos r| < 1 := by
    refine (abs_cos_le_one r).lt_of_ne fun e => ?_
    have a := sq_abs (cos r)
    rw [e] at a
    linarith only [a,v,sin_sq_add_cos_sq r]
  have cut : r*0 < (1-|cos r|)/4 := by linarith only [p]
  have h : sin r ^ 2 / 8 < sin r * sin (r*(1+0)) := by
    rw [add_zero,mul_one]
    nlinarith only [v]
  have f : Continuous (fun δ : ℝ => r*δ) := by fun_prop
  have g : Continuous (fun δ : ℝ => sin r * sin (r*(1+δ))) := by fun_prop
  obtain ⟨η,pos,ok⟩ := Metric.eventually_nhds_iff.mp
    (((f.tendsto 0).eventually (gt_mem_nhds cut)).and ((g.tendsto 0).eventually (lt_mem_nhds h)))
  refine ⟨η,pos,fun δ nn lt => ?_⟩
  obtain ⟨a,b⟩ := ok (show dist δ 0 < η by rwa [Real.dist_eq,sub_zero,abs_of_nonneg nn])
  exact ⟨a.le,b.le⟩

private theorem balance {A B V δ H Z : ℝ} (pa : 0 < A) (pb : 0 < B) (pv : 0 ≤ V)
    (x : A*δ ≤ Z) (y : 2*B*H ≤ Z + 4*B*V*δ) :
    A*(2*B)/(2*B+4*B*V+A) * (δ+H) ≤ Z := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left x (show 0 ≤ 2*B+4*B*V by positivity),
    mul_le_mul_of_nonneg_left y pa.le]

theorem Width.gain (k : Width C 1) (sym : -C=C) (pr : 0 < r) (zero : moment C r = 0)
    (escape : ¬ ∀ᵐ t : ℝ, cos (r*(1-absc C t)) = 1 ∨ cos (r*(1+absc C t)) = 1) :
    ∃ c > (0:ℝ), ∃ η > (0:ℝ), ∀ (U : Set P) {δ : ℝ}, Width U δ → δ < η →
      c * (δ + height U) ≤ sin r * moment (C+U) r := by
  have ns := k.sin_ne_zero sym pr zero escape
  obtain ⟨M,pm,mass,left,right⟩ := k.choose_window ns escape
  obtain ⟨η,pos,small⟩ := small_width r ns
  let A := r/4 * ∫ t in Icc (-M) M, spread r (absc C t)
  let B := r/8 * sin r ^ 2
  let V := volume.real (Icc (-M) M)
  have pa : 0 < A := mul_pos (by positivity) mass
  have pb : 0 < B := mul_pos (by positivity) (sq_pos_of_ne_zero ns)
  have pv : 0 ≤ V := measureReal_nonneg
  let c := A*(2*B)/(2*B+4*B*V+A)
  have pc : 0 < c := by unfold c; positivity
  refine ⟨c/r^2,by positivity,η,pos,?_⟩
  intro U δ u lt
  obtain ⟨bound,hs⟩ := small δ u.nn lt
  have k0 := k.moment_limit pr
  have ku := (k.add u).moment_limit pr
  rw [sym,zero] at k0
  rw [neg_add,sym] at ku
  have lim := (ku.const_mul (sin r)).sub (k0.const_mul (sin (r*(1+δ))))
  have h : c * (δ + height U) ≤ sin r * (r^2 * moment (C+U) r) -
      sin (r*(1+δ)) * (r^2 * 0) := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop M] with N mn
    obtain ⟨x,y⟩ := k.window_pair u pr bound hs pm mn left right
    exact balance pa pb pv x y
  rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos pr)]
  linear_combination h

end Matheron.Profile
