import DiskBand

/-! Average the Fourier integral over the disk of directions.
After exchanging the two integrals, rotational invariance removes
the boundary probability without any assumption on its density. -/
open Set MeasureTheory Metric Filter ConvexBody Matheron.Boundary Matheron.Liu
  Matheron.Mean Matheron.Spectrum Matheron.FourRays
open scoped Real RealInnerProductSpace Pointwise Topology
noncomputable section
namespace Matheron.DoubleTilt.Disk
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "D" => Metric.closedBall (0:X) 1

private theorem real_part {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    [IsFiniteMeasure ν] {b : Y → ℝ} (hb : Measurable b) :
    (∫ y, Real.cos (b y) ∂ν) = (∫ y, Complex.exp (Complex.I * (b y : ℂ)) ∂ν).re := by
  let f (y : Y) := Complex.exp (Complex.I * (b y : ℂ))
  have i : Integrable f ν := by
    refine Integrable.of_bound (by unfold f; fun_prop) 1 (Eventually.of_forall fun y => ?_)
    simp [f,Complex.norm_exp]
  have e : (∫ y, (f y).re ∂ν) = (∫ y, f y ∂ν).re := integral_re i
  simpa only [f,Complex.exp_re,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,sub_zero,add_zero,zero_add,Real.exp_zero] using e

def trace (a : ℝ) (μ : Measure ↥(frontier D)) (x : X) :=
  ∫ p : ↥(frontier D), Real.cos (π*a*⟪x,(p : X)⟫) ∂μ

private theorem unit (p : ↥(frontier D)) : ‖(p : X)‖ = 1 := by
  have hp := p.property
  have h : frontier D ⊆ sphere (0:X) 1 := (frontier_closedBall _ one_ne_zero).subset
  simpa only [mem_sphere,dist_zero_right] using h hp

variable {μ : Measure ↥(frontier D)} [IsProbabilityMeasure μ]

theorem exchange (a : ℝ) {u : X} (hu : ‖u‖ = 1) :
    IntegrableOn (trace a μ) D ∧ ∀ s : ℝ, 0 < s →
    (∫ x in s • D, trace a μ x) =
      s^2 * (Fibre.laplace D (frequency u (s*a))).re := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr
    (isCompact_closedBall (0:X) 1).measure_lt_top.ne
  let g (s : ℝ) (x : X) (p : ↥(frontier D)) := Real.cos (π*a*⟪s • x,(p : X)⟫)
  have int (s : ℝ) : Integrable (Function.uncurry (g s)) ((volume.restrict D).prod μ) := by
    have c : Continuous (Function.uncurry (g s)) := by unfold g Function.uncurry; fun_prop
    exact Integrable.of_bound c.aestronglyMeasurable 1
      (Eventually.of_forall fun _ => (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _))
  refine ⟨?_,?_⟩
  · have i := (int 1).integral_prod_left
    simp only [Function.uncurry,g,one_smul] at i
    exact i
  intro s hs
  have slice (p : ↥(frontier D)) : (∫ x in D, g s x p) =
      (Fibre.laplace D (frequency u (s*a))).re := by
    rw [radial hu (unit p)]
    refine (real_part (ν := volume.restrict D) (b := fun x => π*a*⟪s • x,(p : X)⟫)
      (by fun_prop)).trans ?_
    unfold Fibre.laplace
    apply congrArg Complex.re
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change Complex.exp (Complex.I * (↑(π*a*⟪s • x,(p:X)⟫) : ℂ)) = Complex.exp (imaginary (s*a) * (⟪(p:X),x⟫ : ℂ))
    rw [real_inner_smul_left,real_inner_comm (p:X) x]
    simp only [imaginary,Complex.ofReal_mul]
    congr 1
    ring
  have swap := integral_integral_swap (f := g s) (int s)
  simp_rw [slice] at swap
  rw [integral_const,probReal_univ,one_smul] at swap
  have sm := Measure.setIntegral_comp_smul_of_pos volume (trace a μ) D hs
  rw [finrank_euclideanSpace_fin,smul_eq_mul] at sm
  rw [← swap]
  change _ = s^2 * ∫ x in D, trace a μ (s • x)
  rw [sm,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hs.ne'),one_mul]

theorem trace_bound {a : ℝ}
    (zero : ∀ u : X, ‖u‖ = 1 → (∫ p : ↥(frontier D), Complex.exp (frequency u a p) ∂μ) = 0)
    (x : X) (px : 0 < ‖x‖) (hx : ‖x‖ ≤ 1) : ‖trace a μ x‖ ≤ |π*a| * (1-‖x‖) := by
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by rw [show u = ‖x‖⁻¹ • x from rfl,norm_smul,Real.norm_of_nonneg
    (inv_nonneg.mpr px.le),inv_mul_cancel₀ px.ne']
  have xu : ‖x‖ • u = x := smul_inv_smul₀ px.ne' _
  have van : trace a μ u = 0 := by
    have z := zero u hu
    have e := real_part (ν := μ) (b := fun p : ↥(frontier D) => π*a*⟪u,(p:X)⟫) (by fun_prop)
    have f (p : ↥(frontier D)) : frequency u a (p:X) =
        Complex.I * (↑(π*a*⟪u,(p:X)⟫) : ℂ) := by
      change imaginary a * (⟪u,(p:X)⟫ : ℂ) = _
      rw [Complex.ofReal_mul,← mul_assoc]
      rfl
    simp_rw [f] at z
    rw [z,Complex.zero_re] at e
    exact e
  have i (v : X) : Integrable (fun p : ↥(frontier D) => Real.cos (π*a*⟪v,(p : X)⟫)) μ :=
    Integrable.of_bound (by fun_prop) 1
      (Eventually.of_forall fun _ => (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _))
  rw [← sub_zero (trace a μ x),← van,trace,trace,← integral_sub (i x) (i u)]
  refine (norm_integral_le_of_norm_le_const
    (C := |π*a| * (1-‖x‖)) (Eventually.of_forall fun p => ?_)).trans (by rw [probReal_univ,mul_one])
  rw [Real.norm_eq_abs]
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  rw [← mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have eq : ⟪x,(p:X)⟫ = ‖x‖ * ⟪u,(p:X)⟫ := by rw [← real_inner_smul_left,xu]
  rw [eq,← sub_one_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr hx),neg_sub]
  exact mul_le_of_le_one_right (sub_nonneg.mpr hx)
    ((abs_real_inner_le_norm u (p:X)).trans (by rw [hu,unit p,one_mul]))

end Matheron.DoubleTilt.Disk
