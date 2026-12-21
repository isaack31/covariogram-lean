import KernelProfiles
import Mathlib.MeasureTheory.Integral.Layercake

/-! The length of a superlevel set of a decreasing function is a
generalized inverse. Fubini in layer-cake form turns it into a measure
of hinges, without any convention at discontinuities. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Matheron.Contact

private def levelSet (g : ℝ → ℝ) (q : ℝ) := {x | 0 < x ∧ q < g x}
private def levelLength (g : ℝ → ℝ) (q : ℝ) := (volume (levelSet g q)).toReal

private theorem length_measurable (g : ℝ → ℝ) : Measurable (levelLength g) := by
  have anti : Antitone (fun q => volume (levelSet g q)) :=
    fun _ _ le => measure_mono fun _ hx => ⟨hx.1,le.trans_lt hx.2⟩
  exact anti.measurable.ennreal_toReal

variable {g : ℝ → ℝ}

private theorem level_measure (anti : AntitoneOn g (Ioi 0))
    (small : ∀ q > 0, ∃ x > 0, g x < q) {t q : ℝ} (pq : 0 < q) :
    (volume.restrict (Ioc 0 t)) {x | q < g x} = ENNReal.ofReal (min t (levelLength g q)) := by
  let S := levelSet g q
  let r := levelLength g q
  have sub (x : ℝ) (px : 0 < x) (le : g x ≤ q) : S ⊆ Ioc 0 x := by
    intro y hy
    exact ⟨hy.1,le_of_not_gt fun h => hy.2.not_ge ((anti px hy.1 h.le).trans le)⟩
  obtain ⟨a,pa,low⟩ := small q pq
  have fin : volume S ≠ ⊤ := ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; finiteness)
    (measure_mono (sub a pa low.le))
  have upper (x : ℝ) (hx : x ∈ S) : x ≤ r := by
    have incl : Ioc 0 x ⊆ S := fun _ h => ⟨h.1,hx.2.trans_le (anti h.1 hx.1 h.2)⟩
    have m := ENNReal.toReal_mono fin (measure_mono incl)
    rwa [Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hx.1.le] at m
  have lower (x : ℝ) (px : 0 < x) (lt : x < r) : q < g x := by
    by_contra! h
    have m := ENNReal.toReal_mono (by rw [Real.volume_Ioc]; finiteness)
      (measure_mono (sub x px h))
    rw [Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal px.le] at m
    exact lt.not_ge m
  rw [Measure.restrict_apply' measurableSet_Ioc]
  have hi : {x | q < g x} ∩ Ioc 0 t ⊆ Ioc 0 (min t r) :=
    fun x hx => ⟨hx.2.1,le_min hx.2.2 (upper x ⟨hx.2.1,hx.1⟩)⟩
  have lo : Ioo 0 (min t r) ⊆ {x | q < g x} ∩ Ioc 0 t :=
    fun x hx => ⟨lower x hx.1 (hx.2.trans_le (min_le_right _ _)),
      hx.1,(hx.2.trans_le (min_le_left _ _)).le⟩
  exact le_antisymm ((measure_mono hi).trans_eq (by rw [Real.volume_Ioc,sub_zero]))
    (le_trans (by rw [Real.volume_Ioo,sub_zero]) (measure_mono lo))

theorem hinge_measure (anti : AntitoneOn g (Ioi 0)) (nn : ∀ x > 0, 0 ≤ g x)
    (small : ∀ q > 0, ∃ x > 0, g x < q) (int : ∀ t > 0, IntegrableOn g (Ioc 0 t)) :
    ∃ κ : Measure ℝ, SFinite κ ∧ (∀ᵐ s ∂κ, 0 ≤ s) ∧ Integrable (fun s : ℝ => min 1 s) κ ∧
      ∀ t > 0, (∫ s : ℝ, min t s ∂κ) = ∫ x in Ioc 0 t, g x := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let κ := ν.map (levelLength g)
  have meas := length_measurable g
  have hpos : ∀ᵐ s ∂κ, 0 ≤ s := by
    apply ae_map_iff meas.aemeasurable (measurableSet_le measurable_const measurable_id) |>.mpr
    exact Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  have pos (t : ℝ) : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact nn x hx.1
  have repr (t : ℝ) (pt : 0 < t) :
      ∫⁻ s : ℝ, ENNReal.ofReal (min t s) ∂κ = ∫⁻ x in Ioc 0 t, ENNReal.ofReal (g x) := by
    rw [lintegral_eq_lintegral_meas_lt _ (pos t) (int t pt).aemeasurable]
    unfold κ ν
    rw [lintegral_map (by fun_prop) meas]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with q pq
    exact (level_measure anti small pq).symm
  have mom (t : ℝ) (pt : 0 < t) : Integrable (fun s => min t s) κ := by
    refine ⟨(continuous_const.min continuous_id).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (hpos.mono fun _ h => le_min pt.le h),repr t pt]
    exact (hasFiniteIntegral_iff_ofReal (pos t)).mp (int t pt).hasFiniteIntegral
  refine ⟨κ,by unfold κ ν; infer_instance,hpos,mom 1 zero_lt_one,fun t pt => ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (hpos.mono fun _ h => le_min pt.le h)
        (mom t pt).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (pos t) (int t pt).aestronglyMeasurable,repr t pt]

end Matheron.Contact
