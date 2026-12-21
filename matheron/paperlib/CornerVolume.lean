import VolumeLevels
import PWContour

/-! A sharp supporting direction permits rescaling around the contact.
After rescaling, the denominator is bounded below by the integral at
unit scale and the centred numerator tends to zero on every ray. -/
open Set MeasureTheory Filter Module Matheron.Contact Matheron.Liu
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
variable {D : Set X} {J : Set (X × Y)} {x u : X} {t : ℝ}

def sharpContact (D : Set X) (x u : X) :=
  ∃ c : ℝ, 0 < c ∧ ∀ y ∈ D, ⟪u,y-x⟫ ≤ -c * ‖y-x‖

private def coneWeight (D : Set X) (x u : X) (f : X → ℝ) (t : ℝ) (z : X) :=
  Real.exp ⟪u,z⟫ * D.indicator f (x + t⁻¹ • z)

private theorem cone_integral (hD : Body D) (x u : X) {f : X → ℝ}
    (hi : IntegrableOn f D) (ht : 0 < t) :
    Integrable (coneWeight D x u f t) ∧
    (∫ z, coneWeight D x u f t z) =
      (Real.exp (-⟪t • u,x⟫) * ((t⁻¹)^2)⁻¹) * ∫ y in D, Real.exp ⟪t • u,y⟫ * f y := by
  let w (y : X) := Real.exp ⟪t • u,y⟫
  let g := D.indicator (fun y => w y * f y)
  have cw : Continuous w := Real.continuous_exp.comp (innerSL ℝ (t • u)).continuous
  have ig : Integrable g := (integrable_indicator_iff hD.compact.measurableSet).mpr
    (hi.continuousOn_mul cw.continuousOn hD.compact)
  have eq : coneWeight D x u f t = fun z => Real.exp (-⟪t • u,x⟫) * g (x+t⁻¹ • z) := by
    funext z
    unfold coneWeight g w
    by_cases h : x+t⁻¹ • z ∈ D
    · rw [indicator_of_mem h,indicator_of_mem h,← mul_assoc,← Real.exp_add,inner_add_right,
        neg_add_cancel_left,real_inner_smul_left,real_inner_smul_right,mul_inv_cancel_left₀ ht.ne']
    · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero,mul_zero]
  rw [eq]
  refine ⟨((ig.comp_add_left x).comp_smul (inv_ne_zero ht.ne')).const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
    (fun z => g (x+z)) (t⁻¹) (hR := (inv_pos.mpr ht).le),integral_add_left_eq_self,
    finrank_euclideanSpace_fin,smul_eq_mul,← mul_assoc]
  unfold g
  rw [integral_indicator hD.compact.measurableSet]

private theorem cone_lower (hD : Body D) (hx : x ∈ D) (u : X) (ht : 1 ≤ t) :
    (∫ z, coneWeight D x u (fun _ => 1) 1 z) ≤ ∫ z, coneWeight D x u (fun _ => 1) t z := by
  have i : IntegrableOn (fun _ => (1:ℝ)) D :=
    continuous_const.continuousOn.integrableOn_compact hD.compact
  have p := zero_lt_one.trans_le ht
  apply integral_mono (cone_integral hD x u i zero_lt_one).1 (cone_integral hD x u i p).1
  intro z
  simp only [coneWeight,inv_one,one_smul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  by_cases h : x+z ∈ D
  · have mem := hD.convex hx h (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht))
      (inv_pos.mpr p).le (sub_add_cancel _ _)
    rw [smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul] at mem
    rw [indicator_of_mem h,indicator_of_mem mem]
  · rw [indicator_of_notMem h]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

private theorem cone_ray (k : IsCompact J) (v : Convex ℝ J) (x u z : X) :
    Tendsto (fun t => coneWeight (Prod.fst '' J) x u
      (fun y => fibreVolume J y - fibreVolume J x) t z) atTop (𝓝 0) := by
  by_cases hit : ∃ s : ℝ, 0 < s ∧ x + s • z ∈ Prod.fst '' J
  · obtain ⟨s,ps,⟨y,w⟩,mem,eq⟩ := hit
    change y = x + s • z at eq
    subst y
    have inv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have r := inv.div_const s
    rw [zero_div] at r
    have lim : Tendsto (fun t : ℝ => x + t⁻¹ • z) atTop (𝓝 x) := by
      simpa using inv.smul_const z |>.const_add x
    have vol : Tendsto (fun t : ℝ => fibreVolume J (x + t⁻¹ • z)) atTop
        (𝓝 (fibreVolume J x)) := by
      apply tendsto_order.mpr
      refine ⟨fun b hb => ?_,fun b hb => lim.eventually (sec4_upper k x hb)⟩
      have low : Tendsto (fun t : ℝ => (1-4*(t⁻¹/s)) * fibreVolume J x) atTop
          (𝓝 (fibreVolume J x)) := by
        simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (r.const_mul 4)).mul_const (fibreVolume J x)
      filter_upwards [eventually_gt_atTop (0:ℝ),r.eventually (gt_mem_nhds zero_lt_one),
        low.eventually (lt_mem_nhds hb)] with t pt st lt
      have lb := Tangential.sec4_lower k v x mem (t := t⁻¹/s) ⟨by positivity,st.le⟩
      rw [smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul,smul_smul,
        div_mul_cancel₀ _ ps.ne'] at lb
      exact lt.trans_le lb
    have zero := vol.sub_const (fibreVolume J x)
    rw [sub_self] at zero
    have ind : Tendsto (fun t : ℝ => (Prod.fst '' J).indicator
        (fun y => fibreVolume J y - fibreVolume J x) (x + t⁻¹ • z)) atTop (𝓝 0) := by
      have zn := zero.norm
      rw [norm_zero] at zn
      apply squeeze_zero_norm' _ zn
      filter_upwards with t
      by_cases h : x + t⁻¹ • z ∈ Prod.fst '' J
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h,norm_zero]
        exact norm_nonneg _
    simpa [coneWeight] using ind.const_mul (Real.exp ⟪u,z⟫)
  · refine (tendsto_const_nhds (x := (0:ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t pt
    have h : x + t⁻¹ • z ∉ Prod.fst '' J := fun m => hit ⟨_,inv_pos.mpr pt,m⟩
    simp [coneWeight,h]

private theorem cone_zero (hD : Body D) {f : X → ℝ} (hi : IntegrableOn f D)
    {M : ℝ} (bd : ∀ y ∈ D, ‖f y‖ ≤ M) (sharp : sharpContact D x u)
    (ray : ∀ z, Tendsto (fun t => coneWeight D x u f t z) atTop (𝓝 0)) :
    Tendsto (fun t => ∫ z, coneWeight D x u f t z) atTop (𝓝 0) := by
  obtain ⟨c,pc,ineq⟩ := sharp
  have ig : Integrable (fun z : X => Real.exp (-c * ‖z‖)) := by
    have a := (exp_weight_integrable (E := X) (d := 3) (by norm_num)).comp_smul
      (show c / 3 ≠ 0 by positivity)
    refine a.congr (.of_forall fun z => ?_)
    simp only [norm_smul,Real.norm_of_nonneg (show 0 ≤ c / 3 by positivity)]
    congr 1
    ring
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (F := coneWeight D x u f) (f := fun _ => 0) (fun z => Real.exp (-c * ‖z‖) * |M|)
    ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => (cone_integral hD x u hi ht).1.aestronglyMeasurable)
    (by
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t pt
      refine .of_forall fun z => ?_
      unfold coneWeight
      by_cases m : x + t⁻¹ • z ∈ D
      · have h := ineq _ m
        rw [add_sub_cancel_left,real_inner_smul_right,norm_smul,
          Real.norm_of_nonneg (inv_pos.mpr pt).le,← mul_assoc,mul_comm (-c),mul_assoc] at h
        rw [indicator_of_mem m,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul (Real.exp_le_exp.mpr (le_of_mul_le_mul_left h (inv_pos.mpr pt)))
          ((bd _ m).trans (le_abs_self _)) (norm_nonneg _) (Real.exp_pos _).le
      · rw [indicator_of_notMem m,mul_zero,norm_zero]
        positivity)
    (ig.mul_const _) (.of_forall ray)
  simpa only [integral_zero] using lim


private theorem cone_ratio (hD : Body D) (x u : X) {f : X → ℝ} (hi : IntegrableOn f D)
    {r : ℝ} (ht : 0 < t) :
    tiltedMean D u f t - r =
      (∫ z, coneWeight D x u (fun y => f y - r) t z) /
        (∫ z, coneWeight D x u (fun _ => 1) t z) := by
  have ci (a : ℝ) : IntegrableOn (fun _ => a) D :=
    continuous_const.continuousOn.integrableOn_compact hD.compact
  have cw : Continuous (fun y : X => Real.exp ⟪t • u,y⟫) :=
    Real.continuous_exp.comp (innerSL ℝ (t • u)).continuous
  have iw : IntegrableOn (fun y : X => Real.exp ⟪t • u,y⟫) D :=
    cw.continuousOn.integrableOn_compact hD.compact
  have diff : IntegrableOn (fun y => f y - r) D := hi.sub (ci r)
  rw [(cone_integral hD x u diff ht).2,(cone_integral hD x u (ci 1) ht).2,
    mul_div_mul_left _ _ (by positivity)]
  simp only [mul_sub,mul_one]
  rw [integral_sub (hi.continuousOn_mul cw.continuousOn hD.compact) (iw.mul_const r),
    integral_mul_const,sub_div,
    show (∫ y in D, Real.exp ⟪t • u,y⟫) = laplace D (t • u) from rfl,
    mul_div_cancel_left₀ _ (hD.laplace_pos (t • u)).ne']
  rfl

/-- The cone argument applies to bounded measurable observations with a
radial limit. No continuity at the vertex is required. -/
theorem sharp_tilted_limit (hD : Body D) (hx : x ∈ D) (sharp : sharpContact D x u)
    {f : X → ℝ} {M r : ℝ} (iq : IntegrableOn f D) (bound : ∀ y ∈ D, ‖f y‖ ≤ M)
    (ray : ∀ z, Tendsto (fun t : ℝ =>
      Real.exp ⟪u,z⟫ * D.indicator (fun y => f y - r) (x + t⁻¹ • z)) atTop (𝓝 0)) :
    Tendsto (tiltedMean D u f) atTop (𝓝 r) := by
  have ci (a : ℝ) : IntegrableOn (fun _ => a) D :=
    continuous_const.continuousOn.integrableOn_compact hD.compact
  let B (t : ℝ) := ∫ z, coneWeight D x u (fun _ => 1) t z
  have pos : 0 < B 1 := by
    unfold B
    rw [(cone_integral hD x u (ci 1) zero_lt_one).2]
    simp only [mul_one,one_smul,inv_one,one_pow]
    exact mul_pos (Real.exp_pos _) (hD.laplace_pos _)
  have zero := cone_zero hD (iq.sub (ci r)) (M := M + ‖r‖)
    (fun y hy => (norm_sub_le _ _).trans (add_le_add_left (bound y hy) _)) sharp ray
  have lim := zero.norm.div_const (B 1)
  rw [norm_zero,zero_div] at lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have low : B 1 ≤ B t := cone_lower hD hx u ht
  rw [cone_ratio hD x u iq (zero_lt_one.trans_le ht),norm_div,
    Real.norm_of_nonneg (pos.le.trans low)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) pos low

theorem sharp_volume_mean (k : IsCompact J) (v : Convex ℝ J) (hD : Body (Prod.fst '' J))
    (hx : x ∈ Prod.fst '' J) (sharp : sharpContact (Prod.fst '' J) x u) :
    Tendsto (tiltedMean (Prod.fst '' J) u (fibreVolume J)) atTop (𝓝 (fibreVolume J x)) := by
  obtain ⟨iq,_,bound⟩ := fibreVolume_bounds k
  exact sharp_tilted_limit hD hx sharp iq bound (cone_ray k v x u)

end Matheron.Boundary
