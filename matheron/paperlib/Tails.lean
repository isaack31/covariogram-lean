import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Tails
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {μ ν : Measure E}

/-! Inverting the absolute projection tails on punctured space.
The measures need not be finite near zero. No atom at zero can be
recovered, so all conclusions are restricted to its complement. -/

def Growth (μ : Measure E) : Prop :=
  ∀ v : E, ∃ R : ℝ≥0∞, R < ∞ ∧ ∀ t : ℝ, 0 < t →
    μ {x | t < |⟪x,v⟫|} * ENNReal.ofReal t ≤ R

def EqualTails (μ ν : Measure E) : Prop :=
  ∀ (v : E) (t : ℝ), 0 < t → μ {x | t < |⟪x,v⟫|} = ν {x | t < |⟪x,v⟫|}

def defect (v x : E) := 1 - Real.cos ⟪x,v⟫

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem defect_nn (v x : E) : 0 ≤ defect v x := sub_nonneg.mpr (Real.cos_le_one _)

omit [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem Growth.finite (h : Growth μ) (v : E) (t : ℝ) (ht : 0 < t) :
    μ {x | t < |⟪x,v⟫|} ≠ ∞ := by
  obtain ⟨R, fin, bd⟩ := h v
  intro e
  have lt := lt_of_le_of_lt (bd t ht) fin
  rw [e, ENNReal.top_mul (ENNReal.ofReal_pos.mpr ht).ne'] at lt
  exact lt_irrefl _ lt

omit [SecondCountableTopology E] [CompleteSpace E] in
theorem Growth.integrable_defect (h : Growth μ) (v : E) : Integrable (defect v) μ := by
  let f := fun x : E => min 1 |⟪x,v⟫|
  have nn (x : E) : 0 ≤ f x := le_min zero_le_one (abs_nonneg _)
  have cf : Continuous f := by unfold f; fun_prop
  have layer := lintegral_comp_eq_lintegral_meas_lt_mul (f := f) (g := fun t => t) μ
    (Eventually.of_forall nn) cf.aemeasurable (fun t _ => continuous_id.intervalIntegrable _ _)
    ((ae_restrict_mem measurableSet_Ioi).mono (fun _ hx => le_of_lt hx))
  obtain ⟨R, fin, bd⟩ := h v
  have aux : Integrable (fun x => f x ^ 2 / 2) μ := by
    refine ⟨(by fun_prop : Continuous (fun x => f x ^ 2 / 2)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => by
        exact div_nonneg (sq_nonneg (f x)) (by norm_num : (0:ℝ) ≤ 2))).mpr ?_⟩
    simp only [integral_id, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero] at layer
    rw [layer]
    refine lt_of_le_of_lt (b := ∫⁻ t in Ioi (0 : ℝ), (Ioc (0:ℝ) 1).indicator
      (fun _ => R) t) (lintegral_mono_ae ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      by_cases tle : t ≤ 1
      · rw [indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht,tle⟩)]
        refine le_trans (mul_le_mul_of_nonneg_right (measure_mono ?_) (bot_le)) (bd t ht)
        exact fun x hx => lt_of_lt_of_le hx (min_le_right (1:ℝ) |⟪x,v⟫|)
      · have no : {x | t < f x} = ∅ :=
          eq_empty_of_forall_notMem fun x hx => tle (le_trans (le_of_lt hx) (min_le_left (1:ℝ) |⟪x,v⟫|))
        simp [no]
    · rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const]
      exact ENNReal.mul_lt_top fin (lt_of_le_of_lt (Measure.restrict_le_self _) measure_Ioc_lt_top)
  apply (aux.const_mul 4).mono' (by unfold defect; fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (defect_nn v x)]
  change 1 - Real.cos ⟪x,v⟫ ≤ 4 * (min 1 |⟪x,v⟫| ^ 2 / 2)
  rcases le_total 1 |⟪x,v⟫| with ge | le
  · rw [min_eq_left ge]
    linarith [Real.neg_one_le_cos ⟪x,v⟫]
  · rw [min_eq_right le, sq_abs]
    linarith [Real.one_sub_sq_div_two_le_cos (x := ⟪x,v⟫), sq_nonneg ⟪x,v⟫]


/-- The projections onto positive radii are determined by their tails,
including atoms at a positive threshold. -/
private theorem projections {m n : Measure ℝ}
    (finite : ∀ a : ℝ, 0 < a → m (Ioi a) ≠ ∞)
    (tails : ∀ a : ℝ, 0 < a → m (Ioi a) = n (Ioi a)) :
    m.restrict (Ioi 0) = n.restrict (Ioi 0) := by
  let U := fun a : Ioi (0 : ℝ) => Ioi a.val
  obtain ⟨S, count, hS⟩ := TopologicalSpace.isOpen_iUnion_countable U (fun _ => isOpen_Ioi)
  have union : ⋃ a, U a = Ioi 0 := by
    ext x
    simp only [mem_iUnion, U, mem_Ioi]
    exact ⟨fun ⟨a,ha⟩ => lt_trans a.property ha, fun hx =>
      ⟨⟨x/2, half_pos hx⟩, half_lt_self hx⟩⟩
  rw [← union, ← hS]
  apply (Measure.restrict_biUnion_congr count).mpr
  intro a _
  have fm : IsFiniteMeasure (m.restrict (U a)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (finite _ a.property)
  have fn : IsFiniteMeasure (n.restrict (U a)) := by
    constructor
    rw [Measure.restrict_apply_univ, show U a = Ioi a.val from rfl, ← tails _ a.property]
    exact lt_top_iff_ne_top.mpr (finite _ a.property)
  apply Measure.ext_of_Iic
  intro b
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _),
    Measure.restrict_apply_univ, Measure.restrict_apply_univ,
    Measure.restrict_apply measurableSet_Ioi, Measure.restrict_apply measurableSet_Ioi]
  unfold U
  rw [Ioi_inter_Ioi, tails _ a.property, tails _ (lt_of_lt_of_le a.property (le_max_right b _))]

omit [SecondCountableTopology E] [CompleteSpace E] in
theorem EqualTails.cosine (h : EqualTails μ ν) (fin : Growth μ) (v : E) :
    (∫ x, defect v x ∂μ) = ∫ x, defect v x ∂ν := by
  let F := fun x : E => |⟪x,v⟫|
  have mf : Measurable F := by unfold F; fun_prop
  have eq : (μ.map F).restrict (Ioi 0) = (ν.map F).restrict (Ioi 0) := by
    apply projections
    · intro a ha
      rw [Measure.map_apply mf measurableSet_Ioi]
      exact fin.finite v a ha
    · intro a ha
      rw [Measure.map_apply mf measurableSet_Ioi, Measure.map_apply mf measurableSet_Ioi]
      exact h v a ha
  let g := fun t : ℝ => 1 - Real.cos (max t 0)
  have rep (m : Measure E) : (∫ x, defect v x ∂m) =
      ∫ t, g t ∂(m.map F).restrict (Ioi 0) := by
    have nonpos (t : ℝ) (ht : t ∉ Ioi (0 : ℝ)) : g t = 0 := by
      have le : t ≤ 0 := le_of_not_gt ht
      simp [g, max_eq_right le]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero nonpos,
      integral_map mf.aemeasurable (show Continuous g by unfold g; fun_prop).aestronglyMeasurable]
    simp [F, g, defect, Real.cos_abs]
  rw [rep μ, rep ν, eq]


def weight (b x : E) := ENNReal.ofReal (defect b x)

omit [SecondCountableTopology E] [CompleteSpace E] in
private theorem weight_mble (b : E) : Measurable (weight b) := by
  unfold weight defect
  fun_prop

omit [SecondCountableTopology E] [CompleteSpace E] in
private theorem Growth.weight_finite (h : Growth μ) (b : E) :
    IsFiniteMeasure (μ.withDensity (weight b)) :=
  isFiniteMeasure_withDensity (h.integrable_defect b).lintegral_lt_top.ne

omit [SecondCountableTopology E] [CompleteSpace E] in
private theorem char_real (even : μ.map Neg.neg = μ) (b v : E) :
    (charFun (μ.withDensity (weight b)) v).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [← charFun_neg, charFun_apply, charFun_apply,
      integral_withDensity_eq_integral_toReal_smul (weight_mble b)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul (weight_mble b)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  conv_rhs => rw [← even]
  rw [integral_map measurable_neg.aemeasurable (by simp only [weight, ENNReal.toReal_ofReal (defect_nn _ _)]; unfold defect; fun_prop)]
  simp [weight, defect, inner_neg_left, inner_neg_right, Real.cos_neg]

/- A centred second difference turns an infinite measure into a finite
one, whose Fourier transform is determined by the cosine defects. -/
omit [SecondCountableTopology E] [CompleteSpace E] in
theorem Growth.second_difference (h : Growth μ) (b v : E) :
    2 * (charFun (μ.withDensity (weight b)) v).re =
    (∫ x, defect (v+b) x ∂μ) + (∫ x, defect (v-b) x ∂μ) - 2 * ∫ x, defect v x ∂μ := by
  let := h.weight_finite b
  have int : Integrable (fun x => Complex.exp (↑⟪x,v⟫ * Complex.I)) (μ.withDensity (weight b)) :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => by simp)
  have re : (charFun (μ.withDensity (weight b)) v).re =
      ∫ x, Real.cos ⟪x,v⟫ ∂μ.withDensity (weight b) := by
    rw [charFun_apply]
    have eq := integral_re int
    change (∫ x, (Complex.exp (↑⟪x,v⟫ * Complex.I)).re ∂μ.withDensity (weight b)) =
      (∫ x, Complex.exp (↑⟪x,v⟫ * Complex.I) ∂μ.withDensity (weight b)).re at eq
    simpa only [Complex.exp_ofReal_mul_I_re] using eq.symm
  rw [re, integral_withDensity_eq_integral_toReal_smul (weight_mble b)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_add (h.integrable_defect _) (h.integrable_defect _), ← integral_const_mul,
    ← integral_const_mul, ← integral_sub ((h.integrable_defect (v+b)).fun_add (h.integrable_defect (v-b)))
      ((h.integrable_defect v).const_mul 2)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [weight, ENNReal.toReal_ofReal (defect_nn _ _), smul_eq_mul]
  unfold defect
  rw [inner_add_right, inner_sub_right, Real.cos_add, Real.cos_sub]
  ring

theorem EqualTails.weighted (h : EqualTails μ ν) (g : Growth μ) (k : Growth ν)
    (em : μ.map Neg.neg = μ) (en : ν.map Neg.neg = ν) (b : E) :
    μ.withDensity (weight b) = ν.withDensity (weight b) := by
  let := g.weight_finite b
  let := k.weight_finite b
  apply Measure.ext_of_charFun
  funext v
  apply Complex.ext
  · apply (mul_right_inj' (show (2:ℝ) ≠ 0 by norm_num)).mp
    rw [g.second_difference, k.second_difference, h.cosine g, h.cosine g, h.cosine g]
  · rw [char_real em, char_real en]


omit [SecondCountableTopology E] [CompleteSpace E] in
private theorem cancel (μ : Measure E) (b : E) :
    ((μ.withDensity (weight b)).restrict {x | 0 < defect b x}).withDensity
      (fun x => (weight b x)⁻¹) = μ.restrict {x | 0 < defect b x} := by
  have ms : MeasurableSet {x | 0 < defect b x} :=
    (isOpen_lt continuous_const (show Continuous (defect b) by unfold defect; fun_prop)).measurableSet
  rw [restrict_withDensity ms]
  exact withDensity_inv_same (weight_mble b)
    ((ae_restrict_mem ms).mono fun _ hx => (ENNReal.ofReal_pos.mpr hx).ne')
    (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)

/-- Even measures with O(1/t) projection tails are determined away
from the origin. No finite total mass assumption is made. -/
theorem EqualTails.off_zero (h : EqualTails μ ν) (g : Growth μ) (k : Growth ν)
    (em : μ.map Neg.neg = μ) (en : ν.map Neg.neg = ν) :
    μ.restrict {0}ᶜ = ν.restrict {0}ᶜ := by
  let U := fun b : E => {x | 0 < defect b x}
  have cover : ⋃ b, U b = {0}ᶜ := by
    ext x
    rw [mem_iUnion, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨b,hb⟩ rfl
      simp [U, defect] at hb
    · intro hx
      refine ⟨(Real.pi / ‖x‖^2) • x, ?_⟩
      change 0 < 1 - Real.cos ⟪x,(Real.pi / ‖x‖^2) • x⟫
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)), Real.cos_pi]
      norm_num
  obtain ⟨S, count, hs⟩ := TopologicalSpace.isOpen_iUnion_countable U
    (fun b => isOpen_lt continuous_const (show Continuous (defect b) by unfold defect; fun_prop))
  rw [← cover, ← hs]
  apply (Measure.restrict_biUnion_congr count).mpr
  intro b _
  unfold U
  rw [← cancel μ b, ← cancel ν b, h.weighted g k em en b]

end Matheron.Tails
