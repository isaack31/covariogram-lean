import Mathlib.Analysis.Calculus.LineDeriv.Basic
import WeakField
import ShiftBounds

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem axis_slope {F G : E → ℝ} {a b : E →L[ℝ] ℝ} {x : E}
    (da : HasFDerivAt F a x) (db : HasFDerivAt G b x) (v : E) :
    Tendsto (fun t : ℝ => t⁻¹ * (Real.exp (F (x + t • v) + G (x - t • v)) -
      Real.exp (F x + G x))) (𝓝[>] 0) (𝓝 (Real.exp (F x + G x) * (a v + b (-v)))) := by
  have pf : HasDerivAt (fun t : ℝ => F (x + t • v)) (a v) 0 := da.hasLineDerivAt v
  have pg : HasDerivAt (fun t : ℝ => G (x - t • v)) (b (-v)) 0 := by
    simpa only [HasLineDerivAt, smul_neg, ← sub_eq_add_neg] using db.hasLineDerivAt (-v)
  simpa only [zero_add, zero_smul, add_zero, sub_zero, smul_eq_mul] using
    (pf.fun_add pg).exp.tendsto_slope_zero_right

private theorem axis_deriv (hK : Body K) (h : ShiftFamily K A B p)
    (a : ContDiff ℝ 1 A) (b : ContDiff ℝ 1 B) (x v : E) :
    Tendsto (fun t : ℝ => t⁻¹ * (Real.exp (A (x + t • v) + B (x - t • v)) -
      Real.exp (A x + B x))) (𝓝[>] 0)
      (𝓝 (laplace K x * ⟪derivativeField (A-B) (smooth_diff a b) x,v⟫)) := by
  have da := (a.differentiable (by simp) x).hasFDerivAt
  have db := (b.differentiable (by simp) x).hasFDerivAt
  have grad := (derivativeField_spec (A-B) (smooth_diff a b) x).unique (da.sub db)
  rw [← innerSL_apply_apply ℝ, grad, sub_apply, sub_eq_add_neg, ← map_neg,
    h.laplace_eq hK]
  exact axis_slope da db v

theorem ShiftFamily.increment_limit (hK : Body K) (h : ShiftFamily K A B p)
    (a : ContDiff ℝ 1 A) (b : ContDiff ℝ 1 B) (x v : E) :
    Tendsto (fun t => ∫ y in K, Tilt x y * increment p v t y) (𝓝[>] 0)
      (𝓝 (laplace K x * ⟪derivativeField (A-B) (smooth_diff a b) x,v⟫)) := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.compact.measure_lt_top.ne
  refine (axis_deriv hK h a b x v).congr' (Eventually.of_forall fun t => ?_)
  rw [← h.first, ← h.laplace_eq hK]
  have m := tilt_memLp hK x
  have hi : IntegrableOn (fun y => Tilt x y * p (t • v) y) K volume :=
    m.integrable_mul (h.memLp _)
  change t⁻¹ * ((_ : ℝ) - ∫ y in K, Tilt x y) = _
  rw [← integral_sub hi (m.integrable (by norm_num)), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold increment
  ring

/-- An actual weak limit of shifted inverse increments on K. It represents
the corresponding component of the gradient for every real tilt at once. -/
theorem ShiftFamily.field (hK : Body K) (hL : Body L)
    (h : ShiftFamily K A B p) (g : ShiftFamily L A (reflect B) q)
    (wgt : WeightIdentity K L p q) (a : ContDiff ℝ 1 A) (b : ContDiff ℝ 1 B) (v : E) :
    ∃ (s : ℕ → ℝ) (X : Lp ℝ 2 (volume.restrict K)), Tendsto s atTop (𝓝[>] 0) ∧
      (∀ φ : E → ℝ, MemLp φ 2 (volume.restrict K) →
        Tendsto (fun k => ∫ y in K, φ y * increment p v (s k) y) atTop
          (𝓝 (∫ y in K, φ y * X y))) ∧
      ∀ x, (∫ y in K, Tilt x y * X y) =
        laplace K x * ⟪derivativeField (A-B) (smooth_diff a b) x,v⟫ := by
  obtain ⟨C,hC⟩ := h.increment_bound hK hL g wgt v
  obtain ⟨t,ht⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually hC)
  let r (k : ℕ) := t (k + N)
  have tr : Tendsto r atTop (𝓝[>] 0) := ht.comp (tendsto_add_atTop_nat N)
  let u (k : ℕ) := (h.increment_mem hK v (r k)).toLp _
  obtain ⟨j,X,hj,e⟩ := weak_field (u := u) (B := C) (fun k => hN _ (Nat.le_add_left N k))
  have hs := tr.comp hj.tendsto_atTop
  have conv (φ : E → ℝ) (m : MemLp φ 2 (volume.restrict K)) :
      Tendsto (fun k => ∫ y in K, φ y * increment p v (r (j k)) y) atTop
        (𝓝 (∫ y in K, φ y * X y)) := by
    refine (e φ m).congr' (Eventually.of_forall fun k => ?_)
    apply integral_congr_ae
    filter_upwards [(h.increment_mem hK v (r (j k))).coeFn_toLp] with y hy
    exact congrArg (φ y * ·) hy
  exact ⟨_,X,hs,conv,fun x => tendsto_nhds_unique (conv _ (tilt_memLp hK x))
    ((h.increment_limit hK a b x v).comp hs)⟩

end Matheron
