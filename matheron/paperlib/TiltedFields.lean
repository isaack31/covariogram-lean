import WindowMoment

/-! Transform limits on actual four-dimensional fibres from a single
real tilted mean. No trace along the boundary is assumed. -/
open Set MeasureTheory Filter Matheron.Boundary
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
open Tangential
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
variable {D : Set X} {J : Set (X × Y)} {n : X} {δ C : ℝ} {h l : ℕ → ℝ} {d : ChordSides}

/-- A bound at a single depth suffices for domination in the tilted integral. -/
private theorem linear_bound (hd : Body D) (unit : ‖n‖ = 1) {r u : ℝ}
    (pr : 0 < r) (sm : 2*r ≤ normalWidth D n) (pu : 0 < u) :
    chordDiameter D n (r*u) ≤ 2*(1+u)*chordDiameter D n r := by
  have nn (t : ℝ) : 0 ≤ chordDiameter D n t := Metric.diam_nonneg
  have cc := (full_chord_concave hd unit).2
  by_cases large : normalWidth D n < r*u
  · rw [chord_outside hd large]
    exact mul_nonneg (by positivity) (nn _)
  have cut : r*u ∈ Icc 0 (normalWidth D n) := ⟨(mul_pos pr pu).le,le_of_not_gt large⟩
  rcases le_total u 1 with small|big
  · have cmp := cc cut (show 2*r-r*u ∈ Icc 0 (normalWidth D n) from
      ⟨by nlinarith,by nlinarith⟩) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul,show 1/2*(r*u)+1/2*(2*r-r*u) = r by ring] at cmp
    exact le_trans (b := 2*chordDiameter D n r) (by linarith [nn (2*r-r*u)])
      (mul_le_mul_of_nonneg_right (by linarith) (nn r))
  have cmp := cc cut (show (0:ℝ) ∈ Icc 0 (normalWidth D n) from ⟨le_rfl,by linarith⟩)
    (inv_nonneg.mpr pu.le) (sub_nonneg.mpr (inv_le_one_of_one_le₀ big)) (add_sub_cancel _ _)
  simp only [smul_eq_mul,mul_zero,add_zero,show u⁻¹*(r*u) = r by field_simp] at cmp
  have le := (le_add_of_nonneg_right (mul_nonneg
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ big)) (nn 0))).trans cmp
  rw [inv_mul_le_iff₀ pu] at le
  exact le.trans (mul_le_mul_of_nonneg_right (by linarith) (nn r))

theorem SideChart.Converges.domination {S : SideChart D n δ C} (lim : S.Converges h l d)
    (hd : Body D) (pd : 0 < δ) (sc : ThinScales h l) :
    ∃ B, ∀ᶠ j in atTop, ∀ u > (0:ℝ), |rescaledChord D n (h j) (l j) u| ≤ B*(1+u) := by
  have unit : ‖n‖ = 1 := S.normal ▸ S.chart.e.norm_eq_one 1
  have pw := (middle_chord hd unit).1
  have atOne := ((lim 1 one_pos).1.add (lim 1 one_pos).2).eventually
    (gt_mem_nhds (lt_add_one (d.left 1+d.right 1)))
  refine ⟨2*(d.left 1+d.right 1+1),?_⟩
  filter_upwards [atOne,sc.small.eventually (gt_mem_nhds pd),
    sc.small.eventually (gt_mem_nhds (half_pos pw))] with j hj near mid u pu
  have sum := (S.ends (h j) ⟨sc.height j,near.le⟩).2.2.2.2.2
  simp only [mul_one,← add_div,sum] at hj
  rw [rescaledChord,abs_of_nonneg (div_nonneg (show 0 ≤ chordDiameter D n (h j*u) from Metric.diam_nonneg) (sc.width j).le)]
  refine (div_le_div_of_nonneg_right (linear_bound hd unit (sc.height j)
    (by linarith : 2*h j ≤ normalWidth D n) pu) (sc.width j).le).trans ?_
  rw [mul_div_assoc, mul_right_comm (2:ℝ) (d.left 1+d.right 1+1)]
  exact mul_le_mul_of_nonneg_left hj.le (by positivity)

namespace Tangential
variable {S : SideChart (Prod.fst '' J) n δ C}

theorem tilted_deficit (k : IsCompact J) (hd : Body (Prod.fst '' J)) (pd : 0 < δ)
    (reg : RegularPole (Prod.fst '' J) S.chart.p n)
    (avg : Tendsto (tiltedMean (Prod.fst '' J) n (fibreVolume J)) atTop
      (𝓝 (fibreVolume J S.chart.p))) (sc : ThinScales h l) (lim : S.Converges h l d)
    (M : ℝ) (pm : 0 < M) (ε : ℝ) (pe : 0 < ε) :
    ∀ᶠ j in atTop, deficit J S.chart.p (S.chart.fromEnd (l j) (h j)) M
      (projection J (fun i => S.chart.fromEnd (l i) (h i)) j) ≤ ε := by
  obtain ⟨A,same⟩ := S.frame
  obtain ⟨B,growth⟩ := lim.domination hd pd sc
  obtain ⟨iq,L,bq⟩ := fibreVolume_bounds k
  let x := S.chart.p
  let q (y : X) := |fibreVolume J y - fibreVolume J x|
  have ir : IntegrableOn (fun _ => fibreVolume J x) (Prod.fst '' J) :=
    integrableOn_const hd.compact.measure_lt_top.ne
  have meas : Measurable q :=
    continuous_abs.measurable.comp ((measurable_fibreVolume k).sub measurable_const)
  have bd (y) (hy : y ∈ Prod.fst '' J) : ‖q y‖ ≤ L+‖fibreVolume J x‖ := by
    unfold q
    rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add_left (bq y hy) _)
  have face : ∀ y ∈ Prod.fst '' J, ⟪n,y⟫ = hd.support 0 n → y = x := by
    intro y hy eq
    refine reg.1 _ hy (eq.trans ?_)
    exact sub_eq_zero.mp ((S.depth S.chart.p).symm.trans (by simp [ArcChart.depth]))
  obtain ⟨ii,small⟩ := A.error_moment hd meas (iq.sub ir).abs bd (fun _ => abs_nonneg _)
    (tilt_absolute k hd rfl face avg) (Eventually.of_forall sc.height) sc.width sc.small growth
  have tend := small.const_mul (Real.exp M)
  rw [mul_zero] at tend
  filter_upwards [ii,tend.eventually (gt_mem_nhds pe)] with j ij gj
  apply le_trans _ ((A.window_bound S same hd meas bd (fun _ => abs_nonneg _) (sc.width j)
    pm ij).trans gj.le)
  let P := S.chart.fromEnd (l j) (h j)
  let D := Prod.fst '' J
  have eq : (fun z => D.indicator q (P z)) = (P ⁻¹' D).indicator
      (fun z => |fibreVolume J x - fibreVolume J (P z)|) := by
    ext z
    by_cases hz : P z ∈ D <;> simp [hz,q,abs_sub_comm]
  change deficit J x P M (P ⁻¹' D) ≤ ∫ z in box M, D.indicator q (P z)
  rw [eq,setIntegral_indicator (hd.compact.measurableSet.preimage
    (S.chart.continuous_fromEnd (l j) (h j)).measurable)]
  exact (le_abs_self _).trans abs_integral_le_integral_abs

/-- All fixed continuous fibre weights and bounded horizontal drifts are allowed. -/
theorem pole_limits_of_tilt (k : IsCompact J) (hd : Body (Prod.fst '' J)) (pd : 0 < δ)
    (reg : RegularPole (Prod.fst '' J) S.chart.p n)
    (avg : Tendsto (tiltedMean (Prod.fst '' J) n (fibreVolume J)) atTop
      (𝓝 (fibreVolume J S.chart.p))) (sc : ThinScales h l) (lim : S.Converges h l d) :
    PoleLimits J S.chart h l d := by
  obtain ⟨graph,cb,zero,_⟩ := regular_graph hd S reg
  let β := poleDepth (Prod.fst '' J) S.chart
  have c : ContinuousAt (endPoint S.chart β) 0 := by
    unfold β endPoint ArcChart.pointAt
    fun_prop
  have p : endPoint S.chart β 0 = S.chart.p := by simp [β,endPoint,ArcChart.pointAt,zero]
  have hw : Tendsto l atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨sc.narrow,Eventually.of_forall sc.width⟩
  have hh : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨sc.small,Eventually.of_forall sc.height⟩
  have near := (graph.interpolates hw hh sc.ratio).nearby k c hw
  rw [p] at near
  have reg' : RegionLimit (projection J (fun j => S.chart.fromEnd (l j) (h j))) d := by
    rw [funext (end_projection S l h)]
    exact SideChart.region_limit (n := fun _ => n) hd pd (fun _ => S) sc.height sc.width
      sc.small d lim
  intro g a b cg bd
  exact SectionLimit.of_fibres k _ cg (fun j =>
    (S.chart.continuous_fromEnd (l j) (h j)).measurable) reg' near
    (tilted_deficit k hd pd reg avg sc lim) (by intro i; unfold baseWeight; fun_prop)
    (baseWeight_small sc.height sc.width sc.small sc.narrow bd)

end Tangential
end Matheron.Contact
