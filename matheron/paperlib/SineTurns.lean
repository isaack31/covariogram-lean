import TurnModel

/-! The two crossings at the opposite ends of a vertical continuation.
The horizontal frequency c is nonzero. The vertical frequency d can
be zero. The same proof works at both ends. -/
open Set Metric Filter Complex
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Matheron.DoubleTilt.Turn

/-- Sine divided by its argument, extended at the origin. -/
def sinc := dslope sin 0

theorem sinc_eq (z : ℂ) : z * sinc z = sin z := by
  simpa only [sinc,sub_zero,sin_zero,smul_eq_mul] using sub_smul_dslope sin 0 z

theorem sinc_zero : sinc 0 = 1 := by
  rw [sinc,dslope_same,(hasDerivAt_sin 0).deriv,cos_zero]

private theorem diff_sinc (z : ℂ) : AnalyticAt ℂ sinc z :=
  (differentiable_sin.analyticAt z).dslope 0

theorem cos_ne {z : ℂ} (h : sin z = 0) : cos z ≠ 0 := by
  intro eq
  have id := sin_sq_add_cos_sq z
  simp [eq,h] at id

/-- Divide the limit 4 sinc(w) sin(z) by its leading coefficient
at the crossing, in coordinates w = c+u+v and z = d+u-v. -/
def sineModel (c d : ℂ) (p : ℂ × ℂ) :=
  c / (cos c * cos d) * sinc (c+(p.2+p.1)) * sin (d+(p.2-p.1))

theorem sine_unit {c d : ℂ} (nz : c ≠ 0) (hc : sin c = 0) (hd : sin d = 0) :
    ∃ U : ℂ × ℂ → ℂ, ContinuousAt U 0 ∧ U 0 = 1 ∧
      sineModel c d = fun p => U p * (p.2^2-p.1^2) := by
  have sc := (mul_eq_zero.mp ((sinc_eq c).trans hc)).resolve_left nz
  have slope : c * deriv sinc c = cos c := by
    have mul := (hasDerivAt_id' c).mul (diff_sinc c).differentiableAt.hasDerivAt
    have eq : ((fun x : ℂ => x) * sinc) = sin := funext sinc_eq
    rw [eq,sc,mul_zero,zero_add] at mul
    exact mul.unique (hasDerivAt_sin c)
  let U := fun p : ℂ × ℂ => c / (cos c * cos d) *
      dslope sinc c (c+(p.2+p.1)) * dslope sin d (d+(p.2-p.1))
  refine ⟨U,?_,?_,?_⟩
  · have f : Continuous (dslope sinc c) := continuous_iff_continuousAt.mpr fun z =>
      ((diff_sinc z).dslope c).continuousAt
    have g : Continuous (dslope sin d) := continuous_iff_continuousAt.mpr fun z =>
      ((differentiable_sin.analyticAt z).dslope d).continuousAt
    unfold U
    fun_prop
  · simp only [U,Prod.fst_zero,Prod.snd_zero,sub_zero,add_zero,dslope_same,
      (hasDerivAt_sin d).deriv]
    have a := cos_ne hc
    have b := cos_ne hd
    field_simp
    exact slope
  funext p
  have a := sub_smul_dslope sinc c (c+(p.2+p.1))
  have b := sub_smul_dslope sin d (d+(p.2-p.1))
  rw [add_sub_cancel_left,smul_eq_mul,sc,sub_zero] at a
  rw [add_sub_cancel_left,smul_eq_mul,hd,sub_zero] at b
  unfold sineModel U
  rw [← a,← b]
  ring

theorem turns_of_sine_limit {A B : ℕ → ℂ → ℂ → ℂ}
    {c d : ℂ} (nz : c ≠ 0) (hc : sin c = 0) (hd : sin d = 0)
    (ca : ∀ n, Continuous (Function.uncurry (A n))) (cb : ∀ n, Continuous (Function.uncurry (B n)))
    (da : ∀ n v, Differentiable ℂ (A n v)) (db : ∀ n v, Differentiable ℂ (B n v))
    (lim : TendstoLocallyUniformly (fun n => Function.uncurry (A n * B n))
      (sineModel c d) atTop) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop,
      (∀ t ∈ Icc (-r) r, ∀ u ∈ closedBall (0:ℂ) (3*r),
        A n t u * B n t u = 0 → A n t (conj u) * B n t (conj u) = 0) →
      (∀ t ∈ Icc (-r) r, ∀ y ∈ Icc (-(3*r)) (3*r), A n t y = 0 → B n t y ≠ 0) →
      Misses (A n) r ∨ Misses (B n) r := by
  obtain ⟨U,cu,unit,eq⟩ := sine_unit nz hc hd
  rw [eq] at lim
  exact turns_of_limit ca cb da db cu unit lim

end Matheron.DoubleTilt.Turn
