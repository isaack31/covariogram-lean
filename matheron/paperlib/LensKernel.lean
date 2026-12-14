import LensPrimitive

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {U : ℝ → E →L[ℝ] ℝ} {F : ℝ → E}

/-- A kernel given by an integrable density and two jumps. The value
at either jump is immaterial in the integral. -/
def cutKernel (F : ℝ → E) (p q : E) (H t : ℝ) :=
  ((if 0 < t then p else 0) - (if H < t then q else 0)) + ∫ s in Iio t, F s

private theorem cut_fubini (iu : Integrable U) (iF : Integrable F) (d : ℝ) :
    Integrable (fun y => U y (∫ s in Iio (y-d), F s)) ∧
    (∫ y, U y (∫ s in Iio (y-d), F s)) = cutPair (cutTail U) F d := by
  let W (y s : ℝ) := if s+d < y then U y (F s) else 0
  have act : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have int : Integrable (Function.uncurry W) (volume.prod volume) := by
    have m : MeasurableSet {z : ℝ × ℝ | z.2+d < z.1} :=
      measurableSet_lt (measurable_snd.add_const d) measurable_fst
    have g : Integrable (fun z : ℝ × ℝ => U z.1 (F z.2)) (volume.prod volume) :=
      (iu.norm.mul_prod iF.norm).mono'
        (act.comp_aestronglyMeasurable
          (iu.aestronglyMeasurable.comp_fst.prodMk iF.aestronglyMeasurable.comp_snd))
        (Eventually.of_forall fun z => (U z.1).le_opNorm _)
    exact g.indicator m
  have left (y : ℝ) : (∫ s, W y s) = U y (∫ s in Iio (y-d), F s) := by
    rw [← (U y).integral_comp_comm (iF.integrableOn (s := Iio (y-d))),
      ← integral_indicator measurableSet_Iio]
    exact integral_congr_ae (Eventually.of_forall fun s => by
      simp only [W,indicator,mem_Iio,lt_sub_iff_add_lt])
  have right (s : ℝ) : (∫ y, W y s) = cutTail U (s+d) (F s) := by
    unfold cutTail
    rw [ContinuousLinearMap.integral_apply iu.integrableOn,← integral_indicator measurableSet_Ioi]
    rfl
  constructor
  · have i : Integrable (fun y => ∫ s, W y s) := int.integral_prod_left
    simpa only [left] using i
  · simpa only [left,right,cutPair] using integral_integral_swap (f := W) int

omit [CompleteSpace E] in
private theorem cut_atom (iu : Integrable U) (r d : ℝ) (p : E) :
    Integrable (fun y => U y (if r < y-d then p else 0)) ∧
    (∫ y, U y (if r < y-d then p else 0)) = cutTail U (r+d) p := by
  have eq : (fun y => U y (if r < y-d then p else 0)) =
      (Ioi (r+d)).indicator (fun y => U y p) := by
    funext y
    by_cases h : r+d < y <;> simp [indicator,lt_sub_iff_add_lt,h]
  have i : Integrable (fun y => U y p) := (iu.norm.mul_const ‖p‖).mono'
    ((continuous_id.clm_apply (continuous_const (y := p))).comp_aestronglyMeasurable
      iu.aestronglyMeasurable) (Eventually.of_forall fun y => (U y).le_opNorm _)
  rw [eq,integral_indicator measurableSet_Ioi,cutTail,
    ContinuousLinearMap.integral_apply iu.integrableOn]
  exact ⟨i.indicator measurableSet_Ioi,rfl⟩

/-- Differentiate the overlap with a translated kernel. U itself is
only continuous, and F may be unbounded at either endpoint. -/
theorem cutKernel_derivative (cu : Continuous U) (su : HasCompactSupport U)
    (iF : Integrable F) (p q : E) (H d : ℝ) :
    HasDerivAt (fun x => ∫ y, U y (cutKernel F p q H (y-x)))
      (-(U d p - U (H+d) q + cutPair U F d)) d := by
  have iu := cu.integrable_of_hasCompactSupport (μ := volume) su
  obtain ⟨C,bd⟩ := su.exists_bound_of_continuous cu
  have formula (x : ℝ) : (∫ y, U y (cutKernel F p q H (y-x))) =
      cutTail U (0+x) p - cutTail U (H+x) q + cutPair (cutTail U) F x := by
    obtain ⟨a,ma⟩ := cut_atom iu 0 x p
    obtain ⟨b,mb⟩ := cut_atom iu H x q
    obtain ⟨i,mi⟩ := cut_fubini iu iF x
    simp only [cutKernel,map_add,map_sub]
    have diff : Integrable (fun y => U y (if 0 < y-x then p else 0) -
        U y (if H < y-x then q else 0)) := a.sub b
    rw [integral_add diff i,integral_sub a b,ma,mb,mi]
  simp_rw [formula]
  have r := ((cutTail_pair cu iu 0 d p).sub (cutTail_pair cu iu H d q)).add
    (cutTail_integral cu iu bd iF d)
  convert r using 1
  simp only [zero_add]
  ring

/-- An even overlap with a kernel having two jumps cannot have an
uncompensated contribution from the first jump. F contains the two
small end strips and G is the compact BV interior derivative. -/
theorem cutKernel_obstruction (cu : UniformContinuous U) (su : HasCompactSupport U)
    (iF : Integrable F) {G : ℝ → E} (iG : Integrable G)
    (bv : BoundedVariationOn G univ) (supp : HasCompactSupport G)
    {p q : E} {H c : ℝ} (pc : 0 < c)
    (parity : ∀ d : ℝ, (∫ y, U y (cutKernel (F+G) p q H (y+d))) =
      ∫ y, U y (cutKernel (F+G) p q H (y-d)))
    (edge : ∀ᶠ h in 𝓝[>] (0:ℝ), c*h ≤ U h p + U (-h) p - 2*U 0 p)
    (ends : ∀ᶠ d in 𝓝 (0:ℝ), cutPair U F d = U (H+d) q) : False := by
  let J := fun d : ℝ => ∫ y, U y (cutKernel (F+G) p q H (y-d))
  obtain ⟨C,bd⟩ := su.exists_bound_of_continuous cu.continuous
  refine no_cut_jump (J := J) (A := fun d => U d p)
    bv supp cu (cutPair_integrable cu.continuous bd iG) ?_ ?_ pc edge
  · intro d
    simpa only [J,sub_neg_eq_add] using parity d
  · filter_upwards [ends] with d hd
    have e : cutPair U (F+G) d = cutPair U F d + cutPair U G d := by
      simp only [cutPair,Pi.add_apply,map_add]
      exact integral_add (cutPair_integrable cu.continuous bd iF d)
        (cutPair_integrable cu.continuous bd iG d)
    have r := cutKernel_derivative cu.continuous su (show Integrable (F+G) from iF.add iG) p q H d
    rw [e,hd] at r
    convert r using 1
    ring

end Matheron.Fibre.Modes.Horizontal
