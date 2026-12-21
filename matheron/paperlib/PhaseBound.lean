import PhaseShell

/-! Locally uniform bounds in the frequency, independent of the tilt.
The normalizing mass is that of the base. -/
open Set MeasureTheory Matheron.Contact
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {J : Set (X × Y)}

private theorem weight_bound (k : IsCompact J) (M : ℝ) :
    ∃ B : ℝ, ∀ u : X, ∀ t : ℝ,
      (∫ p in J, Real.exp ⟪t • u,p.1⟫ * M) ≤ laplace (Prod.fst '' J) (t • u) * B := by
  have cf : Continuous (fun _ : X × Y => M) := continuous_const
  obtain ⟨i,B,bd⟩ := fibreIntegral_bounds k cf
  refine ⟨B,fun u t => ?_⟩
  have cw : Continuous (fun x : X => Real.exp ⟪t • u,x⟫) :=
    Real.continuous_exp.comp (innerSL ℝ (t • u)).continuous
  have kd := k.image continuous_fst
  rw [fibreIntegral_fubini k cf cw,laplace,← integral_mul_const]
  refine setIntegral_mono_on (i.continuousOn_mul cw.continuousOn kd)
    ((cw.continuousOn.integrableOn_compact kd).mul_const B) kd.measurableSet ?_
  intro x hx
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bd x hx)) (Real.exp_pos _).le

theorem phaseMean_bound (k : IsCompact J) (base : Body (Prod.fst '' J)) (s : Y)
    (ℓ : Y →L[ℝ] ℂ) {K : Set ℂ} (kc : IsCompact K) :
    ∃ B : ℝ, ∀ z ∈ K, ∀ u : X, ∀ t : ℝ, ‖phaseMean J u s (z • ℓ) t‖ ≤ B := by
  let F (p : ℂ × X × Y) := Complex.exp (p.1 * ℓ (p.2.2+s))
  have c : Continuous F := by unfold F; fun_prop
  obtain ⟨M,bd⟩ := (kc.prod k).exists_bound_of_continuousOn c.continuousOn
  obtain ⟨B,upper⟩ := weight_bound k M
  refine ⟨B,fun z hz u t => ?_⟩
  have hp := base.laplace_pos (t • u)
  rw [phaseMean,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_le_iff₀ hp]
  have cw : Continuous (fun p : X × Y => Real.exp ⟪t • u,p.1⟫ * M) :=
    (Real.continuous_exp.comp ((innerSL ℝ (t • u)).continuous.comp continuous_fst)).mul
      continuous_const
  refine le_trans (norm_integral_le_of_norm_le
    (cw.continuousOn.integrableOn_compact k) ?_) (upper u t)
  filter_upwards [ae_restrict_mem k.measurableSet] with p hp
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (bd (z,p) ⟨hz,hp⟩) (Real.exp_pos _).le

end Matheron.Boundary
