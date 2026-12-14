import LogEnvelope
import GrowthReduction

open Filter Set Metric
open scoped Topology RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Matheron.Liu

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
variable {f : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) → ℂ} {k : ℕ → ℕ}
    {a : C(EuclideanSpace ℝ (Fin n),ℝ)}

theorem axis_scale (t : ℝ) (u : V) : (t:ℂ) • axis u = axis (t • u) := by
  rw [map_smul]
  apply ContinuousLinearMap.ext
  intro x
  exact Complex.coe_smul t (axis u x)

/-- The true normalized logarithm is a lower bound for the cut-off log. -/
theorem AxisGrowth.lower (hf : AxisGrowth f k a) (hk : StrictMono k) (u : V) :
    ∃ p : ℕ → ℝ, Tendsto p atTop (𝓝 (a u)) ∧
      ∀ n, p n ≤ logMean (Scales.grid (k n)) f (axis u) := by
  obtain ⟨A,ax,h⟩ := hf
  let s := Scales.grid ∘ k
  have loss := (Scales.grid_escapes.comp hk).limit
    (tendsto_id.const_div_atTop (A 0))
  refine ⟨fun n => (s n).rate A u + (s n).avg (fun t => A 0 / t),
    by simpa only [add_zero,id_eq,s,Function.comp_apply] using (h.conv u).add loss,?_⟩
  intro m
  dsimp only
  rw [Scales.rate_apply,← Scales.add]
  apply (s m).mono
  intro i _
  let t := (s m).t i
  have ht := (s m).pos i
  have id : (t:ℂ) • axis u = axis (t • u) := axis_scale t u
  change (A (t • u) - A 0) / t + A 0 / t ≤ cutLog t (f ((t:ℂ) • axis u))
  rw [← add_div,sub_add_cancel,cutLog,id,ax,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ht.le)
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (le_max_left _ _))).mpr
    (le_max_left _ _)

theorem logMean_conj (h : ∀ v, f (bar v) = conj (f v)) (s : Scales) (z : ℂ) (u : V) :
    logMean s f (conj z • axis u) = logMean s f (z • axis u) := by
  refine s.congr ?_
  intro t _
  have id : (t:ℂ) • conj z • axis u = bar ((t:ℂ) • z • axis u) := by
    apply ContinuousLinearMap.ext
    intro x
    change (t:ℂ) * (conj z * (⟪u,x⟫:ℂ)) = conj ((t:ℂ) * (z * (⟪u,x⟫:ℂ)))
    simp only [map_mul,Complex.conj_ofReal]
  rw [id,h,cutLog,cutLog,Complex.norm_conj]

theorem positive_disk {z : ℂ} (hz : 0 < z.re) :
    ∃ c R : ℝ, 0 < R ∧ z ∈ ball (c : ℂ) R ∧ ∀ w ∈ closedBall (c : ℂ) R, 0 < w.re := by
  let c := (z.re^2 + z.im^2 + 1)/(2*z.re)
  have hc : 0 < c := by unfold c; positivity
  have d : dist z (c : ℂ) < c := by
    rw [dist_eq_norm]
    have e : 2 * z.re * c = z.re^2 + z.im^2 + 1 := mul_div_cancel₀ _ (by positivity)
    have h := Complex.sq_norm (z - (c : ℂ))
    rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,sub_zero] at h
    nlinarith
  obtain ⟨R,dr,rc⟩ := exists_between d
  refine ⟨c,R,lt_of_le_of_lt dist_nonneg dr,dr,fun w hw => ?_⟩
  rw [mem_closedBall,dist_eq_norm] at hw
  have le := (Complex.re_le_norm ((c : ℂ) - w)).trans
    ((norm_sub_rev _ _).le.trans hw)
  rw [Complex.sub_re,Complex.ofReal_re] at le
  linarith

end Matheron.Liu
