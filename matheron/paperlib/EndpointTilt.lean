import TiltExcess

/-! A two-stage Laplace estimate. The first linear form selects a
face and a second continuous function selects a point on that face.
A single contraction pays for the whole negative part of the phase.
The second tilt is fixed before the first one tends to infinity. -/
open Set MeasureTheory Module Filter Metric
open scoped Topology
noncomputable section
namespace Matheron.Boundary
namespace Endpoint
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {e : E} {f : E →L[ℝ] ℝ} {g q : E → ℝ}

private theorem gap (k : IsCompact K) (cg : Continuous g) (cq : Continuous q)
    (peak : ∀ x ∈ K, f x = f e → g e ≤ g x → 0 < q x)
    (top : ∀ x ∈ K, f x ≤ f e) :
    ∃ d > (0:ℝ), ∀ x ∈ K, q x ≤ 0 → f x + 2*d ≤ f e ∨ g x + 2*d ≤ g e := by
  let D := K ∩ {x | q x ≤ 0}
  by_cases ne : D.Nonempty
  · have kd : IsCompact D := k.inter_right (isClosed_le cq continuous_const)
    let h (x : E) := max (f e - f x) (g e - g x)
    obtain ⟨y,hy,low⟩ := kd.exists_isMinOn ne (show Continuous h by unfold h; fun_prop).continuousOn
    have pos : 0 < h y := by
      by_contra! no
      have le := max_le_iff.mp no
      exact (peak y hy.1 (le_antisymm (top y hy.1) (by linarith [le.1])) (by linarith [le.2])).not_ge hy.2
    refine ⟨h y/2,half_pos pos,fun x hx bad => ?_⟩
    have le : h y ≤ max (f e-f x) (g e-g x) := low (show x ∈ D from ⟨hx,bad⟩)
    rcases le_max_iff.mp le with a|a
    · left; linarith
    right; linarith
  exact ⟨1,one_pos,fun x hx bad => (ne ⟨x,hx,bad⟩).elim⟩

private theorem contract (k : IsCompact K) (cv : Convex ℝ K) (he : e ∈ K)
    (cg : Continuous g) (cq : Continuous q) (unit : q e = 1) {d : ℝ} (hd : 0 < d) :
    ∃ r ∈ Ioo (0:ℝ) 1, ∀ x ∈ K, let y := r • x + (1-r) • e
      y ∈ K ∧ g e ≤ g y + d ∧ 1/2 ≤ q y := by
  have nb : ∀ᶠ y in 𝓝 e, g e - d < g y ∧ 1/2 < q y :=
    ((cg.tendsto e).eventually (lt_mem_nhds (by linarith))).and
      ((cq.tendsto e).eventually (lt_mem_nhds (by linarith)))
  obtain ⟨δ,pδ,good⟩ := Metric.mem_nhds_iff.mp nb
  obtain ⟨R,bd⟩ := k.isBounded.subset_ball e
  have pr : 0 < R := (dist_nonneg (x := e) (y := e)).trans_lt (mem_ball.mp (bd he))
  obtain ⟨r,hr,h⟩ := exists_between (lt_min zero_lt_one (div_pos pδ pr))
  obtain ⟨lt,small⟩ := lt_min_iff.mp h
  refine ⟨r,⟨hr,lt⟩,fun x hx => ?_⟩
  have close : r • x + (1-r) • e ∈ ball e δ := by
    rw [mem_ball,dist_eq_norm,show r • x + (1-r) • e - e = r • (x-e) by module,
      norm_smul,Real.norm_of_nonneg hr.le,← dist_eq_norm]
    exact (mul_lt_mul_of_pos_left (mem_ball.mp (bd hx)) hr).trans ((lt_div_iff₀ pr).mp small)
  obtain ⟨a,b⟩ := good close
  exact ⟨cv hx he hr.le (sub_nonneg.mpr lt.le) (add_sub_cancel _ _),by linarith,b.le⟩

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

private theorem contracted_integral (k : IsCompact K) {Y Z : E → ℝ}
    (cy : Continuous Y) (cz : Continuous Z) (pos : ∀ x ∈ K, 0 ≤ Y x)
    {r : ℝ} (pr : 0 < r) (b : E)
    (inside : ∀ x ∈ K, r • x + b ∈ K) (lower : ∀ x ∈ K, Z x ≤ Y (r • x+b)) :
    r^(finrank ℝ E) * (∫ x in K, Z x) ≤ ∫ x in K, Y x := by
  let G := K.indicator Y
  have m := k.measurableSet
  have ig : Integrable G := (integrable_indicator_iff m).mpr (cy.continuousOn.integrableOn_compact k)
  have iz : Integrable (K.indicator Z) :=
    (integrable_indicator_iff m).mpr (cz.continuousOn.integrableOn_compact k)
  have h : (∫ x, K.indicator Z x) ≤ ∫ x, G (r • x+b) := by
    apply integral_mono iz ((ig.comp_add_right b).comp_smul pr.ne')
    intro x
    by_cases hx : x ∈ K
    · simpa only [G,indicator_of_mem hx,indicator_of_mem (inside x hx)] using lower x hx
    rw [indicator_of_notMem hx]
    exact indicator_nonneg pos _
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x => G (x+b)) r (hR := pr.le),
    integral_add_right_eq_self,smul_eq_mul,integral_indicator m] at h
  unfold G at h
  rw [integral_indicator m] at h
  exact (le_inv_mul_iff₀ (pow_pos pr _)).mp h

/-- Uniformly positive real part for every sufficiently large fixed
secondary tilt. The lower bound may depend on that tilt. -/
theorem lower (k : IsCompact K) (cv : Convex ℝ K) (he : e ∈ K)
    (cg : Continuous g) (cq : Continuous q) (unit : q e = 1)
    (phase : ∀ x ∈ K, -1 ≤ q x) (top : ∀ x ∈ K, f x ≤ f e)
    (peak : ∀ x ∈ K, f x = f e → g e ≤ g x → 0 < q x) :
    ∀ᶠ t : ℝ in atTop, ∃ c > (0:ℝ), ∀ᶠ s : ℝ in atTop,
      c * (∫ x in K, Real.exp (s*f x)) ≤
        ∫ x in K, Real.exp (s*f x) * (Real.exp (t*(g x-g e)) * q x) := by
  obtain ⟨d,pd,away⟩ := gap k cg cq peak top
  obtain ⟨r,⟨pr,lt⟩,move⟩ := contract k cv he cg cq unit pd
  obtain ⟨z,_,bound⟩ := k.exists_isMaxOn ⟨e,he⟩ cg.continuousOn
  let a := r^(finrank ℝ E) / 4
  have pa : 0 < a := by unfold a; positivity
  let b := (1-r) • e
  let φ (x : E) := r • x + b
  have cont : Continuous φ := by unfold φ; fun_prop
  have inside (x) (hx : x ∈ K) : φ x ∈ K := (move x hx).1
  have diff (x) : f (φ x) - f x = (1-r)*(f e-f x) := by
    simp only [φ,b,map_add,map_smul,smul_eq_mul]
    ring
  have pr' := sub_pos.mpr lt
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (-Real.log a/d)] with t pt ht
  refine ⟨a/Real.exp (t*d),div_pos pa (Real.exp_pos _),?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),
    eventually_ge_atTop ((t*(g z-g e+d)-Real.log a)/((1-r)*(2*d)))] with s ps hs
  let A (x : E) := Real.exp (s*f x)
  let H (x : E) := A x * (Real.exp (t*(g x-g e)) * q x)
  let Y (x : E) := Real.exp (t*d) * H x + a * A (φ x)
  have ca : Continuous A := by unfold A; fun_prop
  have ch : Continuous H := by unfold H; fun_prop
  have cy : Continuous Y := by unfold Y; fun_prop
  have increase (x) (hx : x ∈ K) : f x ≤ f (φ x) :=
    sub_nonneg.mp ((diff x).symm ▸ mul_nonneg pr'.le (sub_nonneg.mpr (top x hx)))
  have eq (x) : Y x = Real.exp (s*f x+t*(g x-g e+d)) * q x + a * A (φ x) := by
    unfold Y H A
    rw [show s*f x+t*(g x-g e+d) = t*d+(s*f x+t*(g x-g e)) by ring,
      Real.exp_add,Real.exp_add]
    ring
  have pos (x) (hx : x ∈ K) : 0 ≤ Y x := by
    rw [eq]
    by_cases h : q x ≤ 0
    · have le : s*f x+t*(g x-g e+d) ≤ Real.log a + s*f (φ x) := by
        rcases away x hx h with far|far
        · have jump : (1-r)*(2*d) ≤ f (φ x) - f x := by
            rw [diff]
            exact mul_le_mul_of_nonneg_left (by linarith) pr'.le
          have big := ((div_le_iff₀ (by positivity)).mp hs).trans
            (mul_le_mul_of_nonneg_left jump ps)
          linarith only [big,mul_le_mul_of_nonneg_left (show g x ≤ g z from bound hx) pt]
        linarith only [(div_le_iff₀ pd).mp ht,mul_le_mul_of_nonneg_left far pt,
          mul_le_mul_of_nonneg_left (increase x hx) ps]
      have upper := Real.exp_le_exp.mpr le
      rw [Real.exp_add (Real.log a),Real.exp_log pa] at upper
      unfold A
      linarith only [upper,mul_le_mul_of_nonneg_left (phase x hx)
        (Real.exp_pos (s*f x+t*(g x-g e+d))).le]
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le (le_of_not_ge h))
      (mul_nonneg pa.le (Real.exp_pos _).le)
  have pay (x) (hx : x ∈ K) : (1/2)*A (φ x) ≤ Y (φ x) := by
    have rise : g e ≤ g (φ x) + d := (move x hx).2.1
    have ph : 1/2 ≤ q (φ x) := (move x hx).2.2
    rw [eq,mul_comm (1/2)]
    apply le_add_of_le_of_nonneg _ (mul_nonneg pa.le (Real.exp_pos _).le)
    exact mul_le_mul (Real.exp_le_exp.mpr (le_add_of_nonneg_right
      (mul_nonneg pt (by linarith)))) ph (by norm_num) (Real.exp_pos _).le
  have gain := contracted_integral k cy (continuous_const.mul (ca.comp cont)) pos pr b inside pay
  have ia : IntegrableOn (fun x => A (φ x)) K := (ca.comp cont).continuousOn.integrableOn_compact k
  have ih : IntegrableOn H K := ch.continuousOn.integrableOn_compact k
  change r^finrank ℝ E * (∫ x in K, (1/2)*A (φ x)) ≤
    ∫ x in K, Real.exp (t*d) * H x + a * A (φ x) at gain
  rw [integral_const_mul,integral_add (ih.const_mul _) (ia.const_mul _),
    integral_const_mul,integral_const_mul] at gain
  have mono : (∫ x in K, A x) ≤ ∫ x in K, A (φ x) :=
    setIntegral_mono_on (ca.continuousOn.integrableOn_compact k) ia k.measurableSet
      (fun x hx => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (increase x hx) ps))
  change a / Real.exp (t*d) * (∫ x in K, A x) ≤ ∫ x in K, H x
  rw [div_mul_eq_mul_div,div_le_iff₀ (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left mono pa.le).trans ?_
  unfold a at gain ⊢
  linarith only [gain]

end Endpoint
end Matheron.Boundary
