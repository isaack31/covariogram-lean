import CauchyJets

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

/-! It suffices to realize the common canonical product near the origin
on generic lines. The second germ is forced by the first transform. -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => E →L[ℝ] ℂ

def along (v : V) := (ContinuousLinearMap.id ℂ ℂ).smulRight v

theorem along_coeff (p : FormalMultilinearSeries ℂ (E →L[ℝ] ℂ) ℂ) (v : V) (n : ℕ) :
    (p.compContinuousLinearMap (along v)).coeff n = term p n v := by
  have l1 : along v ∘ (1 : Fin n → ℂ) = fun _ => v := by
    funext i
    exact one_smul ℂ v
  rw [FormalMultilinearSeries.coeff, FormalMultilinearSeries.compContinuousLinearMap_apply,
    l1, term]

theorem along_matches {p : FormalMultilinearSeries ℂ (E →L[ℝ] ℂ) ℂ} {f : ℂ → ℂ} {v : V}
    (b : HasFPowerSeriesAt f (p.compContinuousLinearMap (along v)) 0) : Matches p v f := by
  have eq := b.eq_formalMultilinearSeries b.analyticAt.hasFPowerSeriesAt
  intro n
  have c := congrArg (fun w : FormalMultilinearSeries ℂ ℂ ℂ => w.coeff n) eq
  rw [along_coeff, FormalMultilinearSeries.coeff_ofScalars, div_eq_inv_mul] at c
  exact c

theorem matches_of_germ {v : V} {H : V → ℂ} {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ (E →L[ℝ] ℂ) ℂ}
    (hp : HasFPowerSeriesAt H p 0) (he : ∀ᶠ z : ℂ in 𝓝 0, H (z • v) = f z) :
    Matches p v f := by
  have a : HasFPowerSeriesAt H p (along v 0) := by simpa only [map_zero] using hp
  apply along_matches
  exact a.compContinuousLinearMap.congr he

variable [FiniteDimensional ℝ E]

/-- An affine section and the ambient body use the same integral.
The evaluation point may depend continuously on the section coordinates. -/
theorem transform_image_entire {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {S : Set Y}
    (k : IsCompact S) {a : Y → E} (ca : Continuous a) :
    AnalyticOnNhd ℂ (fun v : V => ∫ x in S, Complex.exp (v (a x))) univ := by
  let : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  let F := fun (v : V) (x : Y) => Complex.exp (v (a x))
  have hc : Continuous (Function.uncurry F) :=
    Complex.continuous_exp.comp (continuous_fst.clm_apply (ca.comp continuous_snd))
  have diff (x : Y) (v : V) : HasFDerivAt (fun w => F w x)
      (F v x • evalDual (a x)) v := (evalDual (a x)).hasFDerivAt.cexp
  have ev : Continuous (evalDual (E := E)) :=
    (continuous_clm_apply (f := evalDual (E := E))).2 fun v => v.continuous
  have dc : Continuous (fun p : V × Y => fderiv ℂ (fun w => F w p.2) p.1) := by
    simp_rw [(diff _ _).fderiv]
    exact hc.smul (ev.comp (ca.comp continuous_snd))
  apply DifferentiableOn.analyticOnNhd_of_finiteDimensional _ isOpen_univ
  intro v _
  exact (hasFDerivAt_integral_of_continuousOn_fderiv (F := F) (𝕜 := ℂ) (μ := volume)
    (univ_mem : univ ∈ 𝓝 v) k k.measurableSet
    k.measure_lt_top.ne (Subset.refl _) hc.continuousOn
    (fun x _ y _ => (diff x y).differentiableAt.differentiableWithinAt)
    dc.continuousOn).differentiableAt.differentiableWithinAt

variable [MeasurableSpace E] [BorelSpace E] {K L : Set E}

/-- Joint, complex holomorphy of the transform, including at the origin. -/
theorem transform_entire (hK : Body K) : AnalyticOnNhd ℂ (exponentialTransform K) univ :=
  transform_image_entire hK.compact (a := id) continuous_id

def centeredTransform (K : Set E) (v : V) :=
  (volume.real K : ℂ)⁻¹ * exponentialTransform K v * Complex.exp (-(v (centre K)))

theorem centered_entire (hK : Body K) : AnalyticOnNhd ℂ (centeredTransform K) univ :=
  (analyticOnNhd_const.mul (transform_entire hK)).mul
    (((evalDual (centre K)).analyticOnNhd univ).neg.cexp)

theorem centered_line (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (v : V) (z : ℂ) :
    centeredTransform K (z • v) = first K L v z * second K L v z := by
  have a := ((ray_valid hK v).products (ray_valid hL v) (ray_identity hK hL eq v) z).1
  rw [ray_deriv hK] at a
  change ray K v z * Complex.exp (-(z * v (centre K))) = _
  rw [a, mul_right_comm, ← Complex.exp_add, mul_comm (v (centre K)),
    add_neg_cancel, Complex.exp_zero, one_mul]
  rfl

/-- Local condition on the common zeros only. The neighborhood in the
line parameter may depend on the direction. -/
def CommonGerm (K L : Set E) : Prop :=
  ∃ (S : Set V) (H : V → ℂ), Generic S ∧ AnalyticAt ℂ H 0 ∧
    ∀ v ∈ S, ∀ᶠ z : ℂ in 𝓝 0, H (z • v) = first K L v z

theorem CommonGerm.interpolate (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (h : CommonGerm K L) :
    ∃ p q : FormalMultilinearSeries ℂ (E →L[ℝ] ℂ) ℂ, Interpolates K L p q := by
  obtain ⟨S, H, generic, an, agree⟩ := h
  obtain ⟨v,hv⟩ := generic.dense.nonempty
  have atZero : H 0 = 1 := by
    have e := (agree v hv).self_of_nhds
    have zv : (0:ℂ) • v = 0 := by ext x; simp
    rw [zv, first, canonical_zero] at e
    exact e
  have nz : H 0 ≠ 0 := by rw [atZero]; exact one_ne_zero
  have bn := ((centered_entire hK) 0 (mem_univ _)).div an nz
  obtain ⟨p,hp⟩ := an
  obtain ⟨q,hq⟩ := bn
  refine ⟨p,q,generic.interpolate hK hL ?_⟩
  intro u hu
  refine ⟨matches_of_germ hp (agree u hu), matches_of_germ hq ?_⟩
  have lim : Tendsto (fun z : ℂ => z • u) (𝓝 0) (𝓝 (0 : V)) := by
    have zz : (0:ℂ) • u = 0 := by ext x; simp
    exact zz ▸ (continuous_id.smul continuous_const).tendsto (0 : ℂ)
  have nonzero : ∀ᶠ z : ℂ in 𝓝 0, H (z • u) ≠ 0 :=
    (hp.analyticAt.continuousAt.tendsto.comp lim).eventually (isOpen_ne.mem_nhds nz)
  filter_upwards [agree u hu, nonzero] with z h1 h2
  rw [Pi.div_apply, centered_line hK hL eq, ← h1, mul_div_cancel_left₀ _ h2]

theorem CommonGerm.factorization (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (h : CommonGerm K L) :
    ∃ A B, Factorization K L A B := by
  obtain ⟨p,q,jets⟩ := h.interpolate hK hL eq
  exact ⟨_,_,jets.factorization hK hL eq⟩

end Matheron.Liu
