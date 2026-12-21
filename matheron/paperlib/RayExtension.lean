import SectionGerm

/-! Continuation of a common germ from the real directions to the
entire complex dual. Cauchy's estimates apply on each compact set
of lines. A complex disk gives a factor two loss on each radius. -/
open Set Metric Filter Matheron.Liu
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "V" => (X →L[ℝ] ℂ)
local notation "Series" => FormalMultilinearSeries ℂ (X →L[ℝ] ℂ) ℂ

theorem unit_axis {u : V} (hu : bar u = u) :
    ∃ x : X, ‖x‖ ≤ 1 ∧ u = (‖u‖ : ℂ) • axis x := by
  by_cases zero : u = 0
  · exact ⟨0,by simp,by rw [zero,map_zero]; ext1 y; simp⟩
  let L := Complex.reCLM.comp u
  let y := (InnerProductSpace.toDual ℝ X).symm L
  have eq : u = axis y := by
    ext1 x
    change u x = (⟪(InnerProductSpace.toDual ℝ X).symm L,x⟫ : ℂ)
    rw [InnerProductSpace.toDual_symm_apply]
    exact (real_form hu x).symm
  have pos := norm_pos_iff.mpr zero
  have le : ‖y‖ ≤ ‖u‖ := by
    have est := u.le_opNorm y
    rw [show u y = (⟪y,y⟫:ℂ) from congrArg (fun v : V => v y) eq,
      Complex.norm_real,real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _)] at est
    nlinarith [norm_nonneg y]
  refine ⟨‖u‖⁻¹ • y,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),← div_eq_inv_mul]
    exact (div_le_one pos).mpr le
  rw [axis_scale,smul_inv_smul₀ pos.ne',← eq]

private theorem unit_bound {F : X → ℂ → ℂ} {p : Series}
    (cf : Continuous (Function.uncurry F)) (af : ∀ x, Differentiable ℂ (F x))
    (jets : ∀ x, Matches p (axis x) (F x)) (R : ℝ) (pr : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ x : X, ‖x‖ ≤ 1 →
      ‖term p n (axis x)‖ ≤ M / R^n := by
  obtain ⟨C,h⟩ := ((isCompact_closedBall (0:X) 1).prod
    (isCompact_sphere (0:ℂ) R)).exists_bound_of_continuousOn cf.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun n x hx => ?_⟩
  have est := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := 0) (C := max C 0) n pr (af x).diffContOnCl
    (fun z hz => (h (x,z) ⟨by simpa using hx,hz⟩).trans (le_max_left _ _))
  rw [jets x n,norm_mul,norm_inv,Complex.norm_natCast,← div_eq_inv_mul]
  rw [div_le_iff₀ (by positivity)]
  convert est using 1
  ring

private theorem disk_coeff {p : Series} {R M : ℝ} (pr : 0 < R) (pm : 0 ≤ M)
    (bound : ∀ n : ℕ, ∀ x : X, ‖x‖ ≤ 1 → ‖term p n (axis x)‖ ≤ M / R^n)
    (n : ℕ) (v : V) : ‖term p n v‖ ≤ M * (2 * ‖v‖ / R)^n := by
  apply disk_bound_of_mono (b := fun r => M * (r/R)^n) (term_analytic p n)
  · intro x hx y _ le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hx pr.le)
      (div_le_div_of_nonneg_right le pr.le) n) pm
  intro u hu t
  obtain ⟨x,hx,eq⟩ := unit_axis hu
  rw [term_smul,norm_mul,norm_pow,norm_smul,eq]
  rw [term_smul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (bound n x hx) (by positivity)) (by positivity)).trans_eq ?_
  rw [← eq,div_pow,mul_pow]
  ring

theorem JointRayGerm.extend {F : X → ℂ → ℂ} (g : JointRayGerm F)
    (cf : Continuous (Function.uncurry F)) (af : ∀ x, Differentiable ℂ (F x)) :
    ∃ H : V → ℂ, AnalyticOnNhd ℂ H univ ∧ ∀ x z, H (z • axis x) = F x z := by
  obtain ⟨H,⟨p,hp⟩,ray⟩ := g
  have jets (x) := matches_of_germ hp (ray x)
  refine ⟨assemble p,?_,fun x => (jets x).line (af x)⟩
  let : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  intro x _
  let b := ‖x‖ + 1
  have pb : 0 < b := by unfold b; positivity
  let U := ball (0:V) b
  have openU : IsOpen U := isOpen_ball
  have inside : x ∈ U := by simp [U,b]
  have pr : 0 < 4*b := by positivity
  obtain ⟨M,pm,bd⟩ := unit_bound cf af jets _ pr
  have bound (n : ℕ) (v : V) (hv : v ∈ U) :
      ‖term p n v‖ ≤ M * ((1:ℝ)/2)^n := by
    have small : ‖v‖ < b := by simpa [U] using hv
    refine (disk_coeff pr pm bd n v).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ?_ n) pm)
    rw [div_le_iff₀ pr]
    linarith
  have geom := summable_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)
  have lim := tendstoUniformlyOn_tsum (geom.mul_left M) bound
  have diff : DifferentiableOn ℂ (assemble p) U := by
    refine lim.differentiableOn (Eventually.of_forall fun _ => ?_) openU
    exact DifferentiableOn.fun_sum fun n _ v _ =>
      (term_analytic p n v (mem_univ _)).differentiableAt.differentiableWithinAt
  exact diff.analyticOnNhd_of_finiteDimensional openU x inside

end Matheron.DoubleTilt
