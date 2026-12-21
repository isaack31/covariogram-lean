import ProfileEnergy
import Continuation
import ComponentRows

/-! Oscillation on a bounded phase domain. Equality of moduli near
one point implies equality of the two positive scales. -/
open Set MeasureTheory Metric Filter
open scoped FourierTransform ComplexConjugate Topology
noncomputable section
namespace Matheron.Contact
variable {J : Set ℝ} {φ : ℝ → ℝ} {b : ℝ}

private theorem analytic_integral {C : Set ℝ} (k : IsCompact C)
    {f : ℝ → ℂ} (hf : IntegrableOn f C) (c : ℂ) :
    AnalyticOnNhd ℝ (fun t : ℝ => ∫ u in C, f u * Complex.exp (c*u*t)) univ := by
  let F (z : ℂ) (u : ℝ) := f u * Complex.exp (c*u*z)
  let G (z : ℂ) (u : ℝ) := Complex.exp (c*u*z) * (c*u)
  let D (z : ℂ) (u : ℝ) := f u * G z u
  have diff : Differentiable ℂ (fun z => ∫ u in C, F z u) := by
    have ig (z) : IntegrableOn (F z) C := hf.mul_continuousOn (by fun_prop) k
    intro z₀
    obtain ⟨R,bd⟩ := ((isCompact_closedBall z₀ 1).prod k).exists_bound_of_continuousOn
      (f := fun p : ℂ × ℝ => G p.1 p.2) (by unfold G; fun_prop)
    have ider : IntegrableOn (D z₀) C := hf.mul_continuousOn (by unfold G; fun_prop) k
    have bound : ∀ᵐ u ∂volume.restrict C, ∀ z ∈ closedBall z₀ 1, ‖D z u‖ ≤ ‖f u‖ * R := by
      filter_upwards [ae_restrict_mem k.measurableSet] with u hu z hz
      exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (bd (z,u) ⟨hz,hu⟩) (norm_nonneg _))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
      (closedBall_mem_nhds z₀ zero_lt_one) (Eventually.of_forall fun z => (ig z).1)
      (ig z₀) ider.1 bound (hf.norm.mul_const R) ?_).2.differentiableAt
    filter_upwards with u z _
    simpa only [F,D,G,mul_one] using!
      (((hasDerivAt_id' z).const_mul (c*u)).cexp.const_mul (f u))
  have an := Complex.analyticOnNhd_univ_iff_differentiable.mpr diff
  exact fun t _ => ((an t (mem_univ _)).restrictScalars (𝕜 := ℝ)).comp
    (Complex.ofRealCLM.analyticAt t)

theorem profile_analytic (m : MeasurableSet J) (bd : Bornology.IsBounded J)
    (hφ : Measurable φ) (b : ℝ) : AnalyticOnNhd ℝ (profileWave J φ b) univ := by
  let c := (b:ℂ)*Complex.I
  have an := analytic_integral bd.isCompact_closure
    (phase_integrable m bd.measure_lt_top.ne hφ b).integrableOn c
  have repr : profileWave J φ b = fun t : ℝ => (b:ℂ) *
      ∫ u in closure J, phaseWeight J φ b u * Complex.exp (c*u*t) := by
    funext t
    rw [profileWave,← integral_indicator m,setIntegral_eq_integral_of_forall_compl_eq_zero]
    · congr 1
      apply integral_congr_ae
      filter_upwards with u
      by_cases hu : u ∈ J
      · rw [indicator_of_mem hu,phaseWeight,indicator_of_mem hu,← Complex.exp_add]
        congr 1
        unfold c
        push_cast
        ring
      simp [phaseWeight,hu]
    · intro u hu
      simp [phaseWeight,show u ∉ J from fun h => hu (subset_closure h)]
  rw [repr]
  exact analyticOnNhd_const.mul an

private theorem analytic_power {f : ℝ → ℂ} (h : AnalyticOnNhd ℝ f univ) :
    AnalyticOnNhd ℝ (fun t => (‖f t‖:ℂ)^2) univ := by
  simp_rw [← Complex.mul_conj']
  exact fun t ht => (h t ht).mul ((Complex.conjCLE.analyticAt _).comp (h t ht))

/-- The interval of equality need not contain the origin or avoid zeros. -/
theorem local_scale_unique {a t : ℝ} (m : MeasurableSet J) (bd : Bornology.IsBounded J)
    (pos : 0 < volume.real J) (hφ : Measurable φ) (ha : 0 < a) (hb : 0 < b)
    (eq : ∀ᶠ u in 𝓝 t, ‖profileWave J φ a u‖ = ‖profileWave J φ b u‖) : a = b := by
  have e := (analytic_power (profile_analytic m bd hφ a)).eq_of_eventuallyEq
    (analytic_power (profile_analytic m bd hφ b)) (z₀ := t) (by
      filter_upwards [eq] with x hx
      simp only [hx])
  apply profile_scale_unique m bd.measure_lt_top.ne pos hφ ha hb
  intro u
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := congrFun e u
  exact_mod_cast h

theorem bounded_oscillation {a : ℝ} (m : MeasurableSet J) (bd : Bornology.IsBounded J)
    (pos : 0 < volume.real J) (hφ : Measurable φ) (ha : 0 < a) (small : a < 1)
    (top : profileWave J φ 1 0 ≠ 0) (bottom : profileWave J φ a 0 ≠ 0) :
    ¬ ∀ t ∈ nonzeroArc (profileWave J φ 1) (profileWave J φ a),
      ‖profileWave J φ 1 t‖ = ‖profileWave J φ a t‖ := by
  intro eq
  have ct (b : ℝ) := continuousOn_univ.mp (profile_analytic m bd hφ b).continuousOn
  have op : IsOpen (nonzeroArc (profileWave J φ 1) (profileWave J φ a)) :=
    ((isOpen_ne_fun (ct 1) continuous_const).inter
      (isOpen_ne_fun (ct a) continuous_const)).connectedComponentIn
  have mem : (0:ℝ) ∈ nonzeroArc (profileWave J φ 1) (profileWave J φ a) :=
    mem_connectedComponentIn ⟨top,bottom⟩
  exact small.ne' (local_scale_unique m bd pos hφ zero_lt_one ha
    (Filter.eventually_of_mem (op.mem_nhds mem) eq))

end Matheron.Contact
