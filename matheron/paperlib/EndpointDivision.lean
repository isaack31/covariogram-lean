import EndpointResidues
import TransverseRows

/-! At the two ends of a row the limiting transforms can be different.
Multiply each quotient on the circle by the opposite weight. Their
limits at the centre then agree, including at a common zero. -/
open Real Set Filter Metric MeasureTheory Polynomial Matheron.Liu
open scoped Topology
noncomputable section
namespace Matheron.Boundary.Endpoint
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (X₂ →L[ℝ] ℂ)
variable {H : ℝ × ℂ → ℂ} {F G M N : ℝ → ℂ → ℂ} {A U V : ℂ → ℂ}
    {J : Set (X₂ × X₂)} {m c d b b' : X₂} {w : W} {p q : ℝ}

private theorem weighted_limit {a : ℝ → ℝ} (t : Tendsto a atTop (𝓝 0))
    (h : Continuous H) {r e : ℝ} (hr : 0 < r) (he : 0 < e)
    (rim : ∀ᶠ x in 𝓝 (0:ℝ), ∀ z ∈ sphere (1:ℂ) r, e < ‖H (x,z)‖)
    (f : ∀ s, Differentiable ℂ (F s))
    (eq : ∀ᶠ s in atTop, ∀ z, M s z = H (a s,z) * F s z)
    (bd : ∃ B, ∀ z ∈ sphere (1:ℂ) r, ∀ s, ‖M s z‖ ≤ B)
    (lim : ∀ z, Tendsto (fun s => M s z) atTop (𝓝 (A z * U z)))
    (dv : Differentiable ℂ V) :
    ∃ x : ℂ, Tendsto (fun s => F s 1) atTop (𝓝 x) ∧
      x * V 1 = circleAverage (fun z => A z * U z * V z / H (0,z)) 1 r := by
  have first := quotient_limit t h hr he rim (.of_forall f) eq bd lim
  refine ⟨_,first,tendsto_nhds_unique (first.mul_const (V 1)) ?_⟩
  apply quotient_limit (F := fun s z => F s z * V z) (M := fun s z => M s z * V z)
    (Z := fun z => A z * U z * V z) t h hr he rim (.of_forall fun s => (f s).mul dv)
  · filter_upwards [eq] with s es z
    rw [es,mul_assoc]
  · obtain ⟨B,hB⟩ := bd
    obtain ⟨C,hC⟩ := (isCompact_sphere (1:ℂ) r).exists_bound_of_continuousOn
      dv.continuous.continuousOn
    refine ⟨B*C,fun z hz s => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hB z hz s) (hC z hz) (norm_nonneg _) ((norm_nonneg _).trans (hB z hz s))
  exact fun z => (lim z).mul_const (V z)

/-- The leading denominator can vanish to arbitrary order at 1.
The limits still satisfy the cross identity, even when both weights vanish. -/
theorem signed_limits (h : Continuous H) (an : AnalyticOnNhd ℂ (fun z => H (0,z)) univ)
    (live : ∃ z, H (0,z) ≠ 0) (zero : H (0,1) = 0)
    (der : DifferentiableAt ℝ (fun x => H (x,1)) 0)
    (f : ∀ s, Differentiable ℂ (F s)) (g : ∀ s, Differentiable ℂ (G s))
    (ep : ∀ᶠ s in atTop, ∀ z, M s z = H (s⁻¹,z) * F s z)
    (em : ∀ᶠ s in atTop, ∀ z, N s z = H (-s⁻¹,z) * G s z)
    (bp : ∀ r : ℝ, ∃ B, ∀ z ∈ sphere (1:ℂ) r, ∀ s, ‖M s z‖ ≤ B)
    (bm : ∀ r : ℝ, ∃ B, ∀ z ∈ sphere (1:ℂ) r, ∀ s, ‖N s z‖ ≤ B)
    (lp : ∀ z, Tendsto (fun s => M s z) atTop (𝓝 (A z * U z)))
    (lm : ∀ z, Tendsto (fun s => N s z) atTop (𝓝 (A z * V z)))
    (du : Differentiable ℂ U) (dv : Differentiable ℂ V) :
    ∃ x y : ℂ, Tendsto (fun s : ℝ => (s:ℂ) * M s 1) atTop (𝓝 x) ∧
      Tendsto (fun s : ℝ => (s:ℂ) * N s 1) atTop (𝓝 y) ∧ x * V 1 + y * U 1 = 0 := by
  obtain ⟨r,hr,e,he,rim⟩ := uniform_circle h an live 1
  have ip := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have im : Tendsto (fun s : ℝ => -s⁻¹) atTop (𝓝 0) := by simpa using ip.neg
  obtain ⟨a,la,ea⟩ := weighted_limit ip h hr he rim f ep (bp r) lp dv
  obtain ⟨b,lb,eb⟩ := weighted_limit im h hr he rim g em (bm r) lm du
  have e : a * V 1 = b * U 1 := by
    rw [ea,eb]
    exact congrArg (fun Z => circleAverage Z 1 r) (funext fun z => by ring)
  obtain ⟨k,pk,mk⟩ := opposite_derivatives (h := fun x => H (x,1)) zero der
  refine ⟨k*a,-k*b,(pk.mul la).congr' ?_,(mk.mul lb).congr' ?_,by linear_combination k * e⟩
  · filter_upwards [ep] with s hs
    rw [hs,mul_assoc]
  filter_upwards [em] with s hs
  rw [hs,mul_assoc]

theorem Residues.of_cross {x y : ℂ} (l : Tendsto (sigma J m c w) atTop (𝓝 x))
    (r : Tendsto (sigma J (-m) d w) atTop (𝓝 y))
    (cross : x * (q * uniform b' w) + y * (p * uniform b w) = 0) :
    Residues J m c d b b' p q w := by
  by_cases nx : x = 0
  · subst x
    by_cases ny : y = 0
    · subst y
      exact ⟨1,0,_,_,one_mul _,one_mul _,by simpa using l,by simpa using r⟩
    rw [zero_mul,zero_add] at cross
    refine ⟨q * uniform b' w / y,1,0,y,?_,div_mul_cancel₀ _ ny,by simpa using l,by simpa using r⟩
    rw [mul_zero,(mul_eq_zero.mp cross).resolve_left ny]
  refine ⟨p * uniform b w / (-x),1,-x,y,div_mul_cancel₀ _ (neg_ne_zero.mpr nx),?_,
    by simpa using l,by simpa using r⟩
  rw [div_mul_eq_mul_div,div_eq_iff (neg_ne_zero.mpr nx)]
  linear_combination cross

end Matheron.Boundary.Endpoint
