import SectionTrace
import FaceTilt
import DualFourier

/-! A face with a unique projected point and a fibre of minimum
volume determines the limiting transform after a real tilt. -/
open Set MeasureTheory MeasureTheory.Measure Filter Matheron.Contact Matheron.Liu
open scoped NNReal Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

theorem tilted_complex_of_deficit {D : Set X} (hD : Body D) (u y : X)
    (face : ∀ x ∈ D, ⟪u,x⟫ = hD.support 0 u → x = y)
    {f : X → ℂ} (hi : IntegrableOn f D) {g : X → ℝ} (ig : IntegrableOn g D)
    (avg : Tendsto (tiltedMean D u g) atTop (𝓝 0))
    (loc : ∀ ε > 0, ∀ᶠ x in 𝓝 y, x ∈ D → ‖f x - f y‖ - g x < ε)
    {M : ℝ} (bd : ∀ x ∈ D, ‖f x - f y‖ - g x ≤ M) :
    Tendsto (fun t : ℝ => (∫ x in D, (Real.exp ⟪t • u,x⟫ : ℂ) * f x) /
      (laplace D (t • u) : ℂ)) atTop (𝓝 (f y)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,small⟩ := Metric.mem_nhds_iff.mp (loc (ε/2) (half_pos he))
  let C := |M| / δ
  have cp : 0 ≤ C := by unfold C; positivity
  let H (x : X) := ε/2 + C * dist x y
  have ch : Continuous H := by unfold H; fun_prop
  have ih : IntegrableOn H D := ch.continuousOn.integrableOn_compact hD.compact
  have low (x : X) (_ : x ∈ D) : ε/2 ≤ H x :=
    le_add_of_nonneg_right (mul_nonneg cp dist_nonneg)
  have dom (x : X) (hx : x ∈ D) : ‖f x - f y‖ ≤ H x + g x := by
    apply sub_le_iff_le_add.mp
    rcases lt_or_ge (dist x y) δ with near | far
    · exact (small (Metric.mem_ball.mpr near) hx).le.trans (low x hx)
    · calc
        _ ≤ |M| := (bd x hx).trans (le_abs_self M)
        _ = C * δ := (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ C * dist x y := mul_le_mul_of_nonneg_left far cp
        _ ≤ H x := le_add_of_nonneg_left (half_pos he).le
  have lim : Tendsto (tiltedMean D u H) atTop (𝓝 (ε/2)) := by
    refine tilted_face_limit hD u ih low (fun b _ => ?_) (fun x hx eq => ?_)
    · exact hD.compact.inter_right (isClosed_le continuous_const ch)
    · rw [face x hx eq]; simp [H]
  have comb := lim.add avg
  rw [add_zero] at comb
  filter_upwards [comb.eventually (gt_mem_nhds (half_lt_self he))] with t ht
  change tiltedMean D u H t + tiltedMean D u g t < ε at ht
  let w (x : X) := Real.exp ⟪t • u,x⟫
  have cw : Continuous w := Real.continuous_exp.comp (innerSL ℝ (t • u)).continuous
  have cw' : Continuous (fun x => (w x : ℂ)) := Complex.continuous_ofReal.comp cw
  have iw : IntegrableOn (fun x => (w x : ℂ)) D :=
    cw'.continuousOn.integrableOn_compact hD.compact
  have num : IntegrableOn (fun x => (w x : ℂ) * f x) D :=
    hi.continuousOn_mul cw'.continuousOn hD.compact
  have den : (∫ x in D, (w x : ℂ)) = (laplace D (t • u) : ℂ) := by
    rw [integral_complex_ofReal]; rfl
  have hp := hD.laplace_pos (t • u)
  have hn : (laplace D (t • u) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have id : (∫ x in D, (w x : ℂ) * f x) / (laplace D (t • u) : ℂ) - f y =
      (∫ x in D, ((w x : ℂ) * f x - (w x : ℂ) * f y)) / (laplace D (t • u) : ℂ) := by
    rw [integral_sub num (iw.mul_const (f y)),integral_mul_const,den]
    field_simp
  change dist ((∫ x in D, (w x : ℂ) * f x) / (laplace D (t • u) : ℂ)) (f y) < ε
  rw [dist_eq_norm,id,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le]
  refine lt_of_le_of_lt ?_ ht
  have iwH := ih.continuousOn_mul cw.continuousOn hD.compact
  have iwg := ig.continuousOn_mul cw.continuousOn hD.compact
  unfold tiltedMean
  rw [← add_div,← integral_add iwH iwg]
  refine div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans ?_) hp.le
  refine setIntegral_mono_on (num.sub (iw.mul_const (f y))).norm
    (iwH.add iwg) hD.compact.measurableSet ?_
  intro x hx
  change ‖(w x : ℂ) * f x - (w x : ℂ) * f y‖ ≤ w x * H x + w x * g x
  have wp : 0 ≤ w x := (Real.exp_pos _).le
  rw [← mul_add,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg wp]
  exact mul_le_mul_of_nonneg_left (dom x hx) wp

theorem tilted_complex_limit {D : Set X} (hD : Body D) (u y : X)
    (face : ∀ x ∈ D, ⟪u,x⟫ = hD.support 0 u → x = y)
    {f : X → ℂ} (hi : IntegrableOn f D) (cf : ContinuousWithinAt f D y)
    {M : ℝ} (bd : ∀ x ∈ D, ‖f x‖ ≤ M) :
    Tendsto (fun t : ℝ => (∫ x in D, (Real.exp ⟪t • u,x⟫ : ℂ) * f x) /
      (laplace D (t • u) : ℂ)) atTop (𝓝 (f y)) := by
  refine tilted_complex_of_deficit hD u y face hi (g := fun _ => 0)
    (by simp) ?_ ?_ (M := M + ‖f y‖) ?_
  · exact tendsto_const_nhds.congr (fun t => by simp [tiltedMean])
  · intro ε he
    have near := (Metric.tendsto_nhds.mp cf) ε he
    simpa only [dist_eq_norm,sub_zero] using eventually_nhdsWithin_iff.mp near
  · intro x hx
    rw [sub_zero]
    exact (norm_sub_le _ _).trans (add_le_add (bd x hx) le_rfl)

def baseAxis (e : Frame) (a : X) : V :=
  (axis a).comp ((ContinuousLinearMap.fst ℝ X Y).comp e.toContinuousLinearMap)

def fibreWeight (e : Frame) (u : V) (p : X × Y) := Complex.exp (u (e.symm p))

variable {K : Set E} (e : Frame)

theorem weight_sep (u : V) (x : X) :
    fibreIntegral (e '' K) (fibreWeight e u) x =
      Complex.exp (u (e.symm (x,0))) *
        ∫ z in sec4 (e '' K) x, Complex.exp (u (e.symm (0,z))) := by
  rw [fibreIntegral,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have eq : e.symm (x,z) = e.symm (x,0) + e.symm (0,z) := by rw [← map_add]; simp
  rw [fibreWeight,eq,map_add,Complex.exp_add]

theorem transform_fubini (hK : Body K) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (u : V) (a : X) (t : ℝ),
      exponentialTransform K (u + (t : ℂ) • baseAxis e a) =
        c * ∫ x in Prod.fst '' (e '' K), (Real.exp ⟪t • a,x⟫ : ℂ) *
          fibreIntegral (e '' K) (fibreWeight e u) x := by
  let : (volume : Measure (X × Y)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let μ := (volume : Measure E).map e
  let : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  let b := μ.addHaarScalarFactor volume
  have hp : (0 : ℝ≥0) < b := addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨(b : ℂ),by exact_mod_cast hp.ne',?_⟩
  intro u a t
  let v := u + (t : ℂ) • baseAxis e a
  let A := e '' K
  have k : IsCompact A := hK.compact.image e.continuous
  let F (q : X × Y) := Complex.exp (v (e.symm q))
  have cf : Continuous F := (v.continuous.comp e.symm.continuous).cexp
  have H := setIntegral_map (μ := volume) (g := e) k.measurableSet
    (f := F) cf.aestronglyMeasurable e.continuous.measurable.aemeasurable
  rw [show A = e '' K from rfl,Set.preimage_image_eq _ e.injective,
    show (volume : Measure E).map e = b • (volume : Measure (X × Y)) from
      isAddLeftInvariant_eq_smul μ volume,
    Measure.restrict_smul,integral_smul_nnreal_measure,NNReal.smul_def,Complex.real_smul] at H
  have tr : exponentialTransform K v = (b : ℂ) * ∫ q in A, F q := by
    simpa only [exponentialTransform,F,A,e.symm_apply_apply] using H.symm
  have cw : Continuous (fun x : X => (Real.exp ⟪t • a,x⟫ : ℂ)) := by fun_prop
  have wt : Continuous (fibreWeight e u) := (u.continuous.comp e.symm.continuous).cexp
  rw [tr,← fibreIntegral_fubini k wt cw]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  have eq : baseAxis e a (e.symm p) = (⟪a,p.1⟫:ℂ) := by
    change (⟪a,(e (e.symm p)).1⟫:ℂ) = _
    rw [e.apply_symm_apply]
  change Complex.exp (u (e.symm p) + (t:ℂ) * baseAxis e a (e.symm p)) = _
  rw [eq,real_inner_smul_left,Complex.ofReal_exp,Complex.ofReal_mul,add_comm,Complex.exp_add]
  rfl

theorem min_fibre_limit (hK : Body K) (hD : Body (Prod.fst '' (e '' K)))
    (a x : X) (face : ∀ y ∈ Prod.fst '' (e '' K), ⟪a,y⟫ = hD.support 0 a → y = x)
    (low : ∀ y ∈ Prod.fst '' (e '' K),
      volume.real (sec4 (e '' K) x) ≤ volume.real (sec4 (e '' K) y)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ u : V, Tendsto (fun t : ℝ =>
      exponentialTransform K (u + (t:ℂ) • baseAxis e a) / (laplace (Prod.fst '' (e '' K)) (t • a) : ℂ))
      atTop (𝓝 (c * fibreIntegral (e '' K) (fibreWeight e u) x)) := by
  obtain ⟨c,nz,ident⟩ := transform_fubini e hK
  refine ⟨c,nz,fun u => ?_⟩
  have k := hK.compact.image e.continuous
  have wt : Continuous (fibreWeight e u) := (u.continuous.comp e.symm.continuous).cexp
  obtain ⟨i,B,bd⟩ := fibreIntegral_bounds k wt
  have cf : ContinuousWithinAt (fibreIntegral (e '' K) (fibreWeight e u)) (Prod.fst '' (e '' K)) x := by
    simp_rw [funext (weight_sep (K := K) e u)]
    exact (show Continuous (fun y : X => Complex.exp (u (e.symm (y,0)))) by fun_prop).continuousWithinAt.mul
      (sec4_integral_min k x low (by fun_prop))
  simp_rw [ident,mul_div_assoc]
  exact (tilted_complex_limit hD a x face i cf bd).const_mul c

end Matheron.Boundary
