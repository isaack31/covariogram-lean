import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! Continuity of a fibre integral at a section of minimum volume.
No continuous selection of translations is required. -/
open Set MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace Matheron.Contact
local notation "X" => EuclideanSpace ℝ (Fin 2)

variable {Y : Type} [NormedAddCommGroup Y]

/-- The original four-dimensional fibres and, more generally, any Euclidean fibre. -/
def sec4 (K : Set (X × Y)) (y : X) := {z : Y | (y,z) ∈ K}

variable {K : Set (X × Y)}

theorem sec4_compact (k : IsCompact K) (y : X) : IsCompact (sec4 K y) :=
  (k.image continuous_snd).of_isClosed_subset
    (k.isClosed.preimage (continuous_const.prodMk continuous_id)) fun w hw => ⟨(y,w),hw,rfl⟩

variable [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  {Z : Type} [RCLike Z]

theorem sec4_excess (k : IsCompact K) (x : X) :
    Tendsto (fun y => volume.real (sec4 K y \ sec4 K x)) (𝓝 x) (𝓝 0) := by
  let A := Prod.snd '' K
  let T (y : X) := sec4 K y \ sec4 K x
  have ka : IsCompact A := k.image continuous_snd
  have mt (y : X) : MeasurableSet (T y) :=
    (sec4_compact k y).measurableSet.diff (sec4_compact k x).measurableSet
  have hi : Integrable (A.indicator (1 : Y → ℝ)) volume :=
    (integrable_indicator_iff ka.measurableSet).mpr (integrableOn_const ka.measure_lt_top.ne)
  have lim : Tendsto (fun y => ∫ z, (T y).indicator (1 : Y → ℝ) z) (𝓝 x)
      (𝓝 (∫ _z : Y, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun y => (T y).indicator (1 : Y → ℝ)) (f := fun _ => 0) _ ?_ ?_ hi ?_
    · exact Eventually.of_forall fun y => (measurable_const.indicator (mt y)).aestronglyMeasurable
    · refine Eventually.of_forall fun y => Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ T y
      · have za : z ∈ A := ⟨(y,z),hz.1,rfl⟩
        simp [hz,za]
      · by_cases za : z ∈ A <;> simp [hz,za]
    · refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
      by_cases hz : z ∈ sec4 K x
      · exact Eventually.of_forall fun y => (indicator_of_notMem (fun h : z ∈ T y => h.2 hz) _).symm
      · have cl : IsClosed {y : X | (y,z) ∈ K} :=
          k.isClosed.preimage (continuous_id.prodMk continuous_const)
        filter_upwards [cl.isOpen_compl.mem_nhds (show x ∉ {y : X | (y,z) ∈ K} from hz)] with y hy
        exact (indicator_of_notMem (fun h : z ∈ T y => hy h.1) _).symm
  simpa only [integral_indicator_one (mt _),integral_zero] using lim

/-- Compare weighted fibres using excess and the signed volume deficit.
No extremality of the reference fibre is required. -/
theorem sec4_integral_gap (k : IsCompact K) (x y : X) {g : Y → Z} (cg : Continuous g)
    {B : ℝ} (hB : ∀ z ∈ Prod.snd '' K, ‖g z‖ ≤ B) :
    ‖(∫ z in sec4 K y, g z) - ∫ z in sec4 K x, g z‖ ≤
      |B| * (2 * volume.real (sec4 K y \ sec4 K x) +
        (volume.real (sec4 K x) - volume.real (sec4 K y))) := by
  have j (y : X) : IntegrableOn g (sec4 K y) :=
    cg.continuousOn.integrableOn_compact (sec4_compact k y)
  have bd (y w : X) : ‖∫ z in sec4 K y \ sec4 K w, g z‖ ≤
      |B| * volume.real (sec4 K y \ sec4 K w) := by
    apply norm_setIntegral_le_of_norm_le_const
      (measure_lt_top_mono sdiff_subset (sec4_compact k y).measure_lt_top)
    exact fun z hz => (hB z ⟨(y,z),hz.1,rfl⟩).trans (le_abs_self B)
  have mx := (sec4_compact k x).measurableSet
  have my := (sec4_compact k y).measurableSet
  have a := measureReal_sdiff_add_inter (μ := volume) my (sec4_compact k x).measure_lt_top.ne
  have b := measureReal_sdiff_add_inter (μ := volume) mx (sec4_compact k y).measure_lt_top.ne
  rw [inter_comm] at a
  have e := integral_inter_add_sdiff my (j x)
  rw [inter_comm] at e
  rw [← integral_inter_add_sdiff mx (j y),← e,add_sub_add_left_eq_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (bd y x) (bd x y)).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [a,b]) (abs_nonneg _)

theorem sec4_integral_min (k : IsCompact K) (x : X)
    (low : ∀ y ∈ Prod.fst '' K, volume.real (sec4 K x) ≤ volume.real (sec4 K y))
    {g : Y → Z} (cg : Continuous g) :
    ContinuousWithinAt (fun y => ∫ z in sec4 K y, g z) (Prod.fst '' K) x := by
  obtain ⟨B,hB⟩ := (k.image continuous_snd).exists_bound_of_continuousOn cg.continuousOn
  have lim : Tendsto (fun y => 2 * |B| * volume.real (sec4 K y \ sec4 K x))
      (𝓝[Prod.fst '' K] x) (𝓝 0) := by
    simpa only [mul_zero] using ((sec4_excess k x).mono_left
      (nhdsWithin_le_nhds (s := Prod.fst '' K))).const_mul (2 * |B|)
  unfold ContinuousWithinAt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [self_mem_nhdsWithin] with y hy
  refine (sec4_integral_gap k x y cg hB).trans ?_
  rw [mul_comm 2 |B|, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (add_le_of_nonpos_right (sub_nonpos.mpr (low y hy))) (abs_nonneg _)

def fibreIntegral (K : Set (X × Y)) (F : X × Y → Z) (x : X) :=
  ∫ z in sec4 K x, F (x,z)

theorem fibreIntegral_eq (k : IsCompact K) (F : X × Y → Z) (x : X) :
    fibreIntegral K F x = ∫ z : Y, K.indicator F (x,z) := by
  rw [fibreIntegral,← integral_indicator (sec4_compact k x).measurableSet]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : (x,z) ∈ K <;> simp [sec4,h]

theorem fibreIntegral_bounds (k : IsCompact K) {F : X × Y → Z} (cf : Continuous F) :
    IntegrableOn (fibreIntegral K F) (Prod.fst '' K) ∧
    ∃ B : ℝ, ∀ x ∈ Prod.fst '' K, ‖fibreIntegral K F x‖ ≤ B := by
  have int : Integrable (K.indicator F) ((volume : Measure X).prod volume) :=
    (integrable_indicator_iff k.measurableSet).mpr (cf.continuousOn.integrableOn_compact k)
  constructor
  · simp_rw [funext (fibreIntegral_eq k F)]
    exact int.integral_prod_left.integrableOn
  obtain ⟨B,hB⟩ := k.exists_bound_of_continuousOn cf.continuousOn
  refine ⟨|B| * volume.real (Prod.snd '' K),fun x _ => ?_⟩
  have sub : sec4 K x ⊆ Prod.snd '' K := fun z hz => ⟨(x,z),hz,rfl⟩
  exact (norm_setIntegral_le_of_norm_le_const (sec4_compact k x).measure_lt_top
    (fun z hz => (hB (x,z) hz).trans (le_abs_self B))).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono sub (k.image continuous_snd).measure_lt_top.ne)
        (abs_nonneg _))

theorem fibreIntegral_fubini (k : IsCompact K) {F : X × Y → Z} (cf : Continuous F)
    {w : X → Z} (cw : Continuous w) :
    (∫ p in K, w p.1 * F p) = ∫ x in Prod.fst '' K, w x * fibreIntegral K F x := by
  have int : Integrable (K.indicator (fun p => w p.1 * F p)) ((volume : Measure X).prod volume) :=
    (integrable_indicator_iff k.measurableSet).mpr
      (((cw.comp continuous_fst).mul cf).continuousOn.integrableOn_compact k)
  rw [Measure.volume_eq_prod,← integral_indicator k.measurableSet,integral_prod _ int,
    ← integral_indicator (k.image continuous_fst).measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Prod.fst '' K
  · rw [indicator_of_mem hx,fibreIntegral_eq k,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : (x,z) ∈ K <;> simp [hz]
  · rw [indicator_of_notMem hx]
    have h (z : Y) : (x,z) ∉ K := fun hz => hx ⟨(x,z),hz,rfl⟩
    simp [h]

end Matheron.Contact
