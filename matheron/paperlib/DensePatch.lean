import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A compact set of directions of positive mass can be used as a new
comparison set. Pass to the closure of a level set of the density
threshold, without assuming that threshold measurable. -/
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology
noncomputable section
namespace Matheron.Contact
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [MeasurableSpace D] [BorelSpace D] (μ : Measure D) [IsFiniteMeasure μ] (F : Set D)

private def thick (δ : ℝ) (x : D) : Prop := ∀ r : ℝ, 0 < r → r < δ →
  3/4 * μ.real (closedBall x r) ≤ μ.real (F ∩ closedBall x r)

private theorem many_thick (pos : μ F ≠ 0) :
    ∃ δ > 0, μ {x | x ∈ F ∧ thick μ F δ x} ≠ 0 := by
  let d (n : ℕ) := 1 / ((n:ℝ)+1)
  let S (n : ℕ) := {x | x ∈ F ∧ thick μ F (d n) x}
  by_contra! h
  have none : ∀ᵐ x ∂μ, x ∉ ⋃ n, S n := by
    have z := measure_iUnion_null (μ := μ)
      (show ∀ n, μ (S n) = 0 from fun n => h (d n) (by unfold d; positivity))
    apply ae_iff.mpr
    rw [show {a | ¬ a ∉ ⋃ n, S n} = ⋃ n, S n by ext; simp]
    exact z
  obtain ⟨x,hx,L,out⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos
    ((Besicovitch.ae_tendsto_measure_inter_div μ F).and (ae_restrict_of_ae none))
  have t : Tendsto (fun r => μ.real (F ∩ closedBall x r) / μ.real (closedBall x r))
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [Function.comp_def,measureReal_def,ENNReal.toReal_div,ENNReal.toReal_one] using
      ((ENNReal.tendsto_toReal (by simp : (1:ℝ≥0∞) ≠ ∞)).comp L)
  obtain ⟨a,pa,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (t.eventually (lt_mem_nhds (by norm_num : (3:ℝ)/4 < 1)))
  obtain ⟨n,hn⟩ := ((show Tendsto d atTop (𝓝 0) from
    tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds (show 0 < a from pa))).exists
  apply out
  refine mem_iUnion.mpr ⟨n,hx,fun r pr sr => ?_⟩
  have q : 3/4 < μ.real (F ∩ closedBall x r) / μ.real (closedBall x r) :=
    sub ⟨pr,sr.trans hn⟩
  rcases (measureReal_nonneg (μ := μ) (s := closedBall x r)).eq_or_lt with z|p
  · rw [← z,mul_zero]; exact measureReal_nonneg
  exact ((lt_div_iff₀ p).mp q).le

omit [NormedSpace ℝ D] [FiniteDimensional ℝ D] in
private theorem thick_closure (mF : MeasurableSet F) {δ : ℝ} {S : Set D}
    (ok : ∀ x ∈ S, thick μ F δ x) {x : D} (hx : x ∈ closure S) :
    thick μ F δ x := by
  intro r pr rd
  obtain ⟨u,anti,big,lim⟩ := exists_seq_strictAnti_tendsto r
  have eq : (⋂ n, closedBall x (u n)) = closedBall x r := by
    ext z
    simp only [mem_iInter,mem_closedBall]
    exact ⟨fun hz => ge_of_tendsto lim (Eventually.of_forall hz),
      fun hz n => hz.trans (big n).le⟩
  have m := tendsto_measure_iInter_atTop (μ := μ) (s := fun n => F ∩ closedBall x (u n))
    (fun _ => (mF.inter isClosed_closedBall.measurableSet).nullMeasurableSet)
    (fun _ _ hle _ hz => ⟨hz.1,closedBall_subset_closedBall (anti.antitone hle) hz.2⟩)
    ⟨0,measure_ne_top _ _⟩
  rw [← inter_iInter,eq] at m
  have L : Tendsto (fun n => μ.real (F ∩ closedBall x (u n))) atTop
      (𝓝 (μ.real (F ∩ closedBall x r))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp m
  apply ge_of_tendsto L
  filter_upwards [lim.eventually (gt_mem_nhds rd)] with n hn
  obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp hx ((u n-r)/2) (by linarith [big n])
  let q := (r+u n)/2
  have l : closedBall x r ⊆ closedBall y q := closedBall_subset_closedBall' (by unfold q; linarith)
  have h : closedBall y q ⊆ closedBall x (u n) := closedBall_subset_closedBall'
    (by rw [dist_comm]; unfold q; linarith)
  exact (mul_le_mul_of_nonneg_left (measureReal_mono l) (by norm_num : (0:ℝ) ≤ 3/4)).trans
    ((ok y hy q (by unfold q; linarith [big n]) (by unfold q; linarith)).trans
      (measureReal_mono (fun _ hz => ⟨hz.1,h hz.2⟩)))

theorem compact_share (k : IsCompact F) (pos : μ F ≠ 0) :
    ∃ (S : Set D) (δ : ℝ), S ⊆ F ∧ IsCompact S ∧ μ S ≠ 0 ∧ 0 < δ ∧
      ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < δ →
        μ.real (ball x r \ F) ≤ μ.real (ball x r)/4 ∧
        μ.real (closedBall x r)/4 ≤ μ.real (F ∩ closedBall x r) := by
  obtain ⟨δ,pδ,good⟩ := many_thick μ F pos
  let S := {x | x ∈ F ∧ thick μ F δ x}
  have sub : closure S ⊆ F := closure_minimal (fun _ hx => hx.1) k.isClosed
  refine ⟨closure S,δ,sub,k.of_isClosed_subset isClosed_closure sub,
    fun z => good (measure_mono_null (show S ⊆ closure S from subset_closure) z),pδ,?_⟩
  intro x hx r pr rd
  have h := thick_closure μ F k.measurableSet (S := S) (δ := δ) (fun _ hy => hy.2) hx
  refine ⟨?_,by linarith [h r pr rd,measureReal_nonneg (μ := μ) (s := closedBall x r)]⟩
  obtain ⟨u,mono,small,lim⟩ := exists_seq_strictMono_tendsto r
  have eq : (⋃ n, closedBall x (u n)) = ball x r := by
    ext z
    simp only [mem_iUnion,mem_closedBall,mem_ball]
    exact ⟨fun ⟨n,hn⟩ => hn.trans_lt (small n),fun hz =>
      (lim.eventually (lt_mem_nhds hz)).exists.imp fun _ he => le_of_lt he⟩
  have m := tendsto_measure_iUnion_atTop (μ := μ) (s := fun n => closedBall x (u n))
    (fun _ _ hle => closedBall_subset_closedBall (mono.monotone hle))
  rw [eq] at m
  have L : Tendsto (fun n => μ.real (closedBall x (u n))) atTop (𝓝 (μ.real (ball x r))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp m
  have b : 3/4 * μ.real (ball x r) ≤ μ.real (F ∩ ball x r) := by
    apply le_of_tendsto (L.const_mul (3/4:ℝ))
    filter_upwards [lim.eventually (lt_mem_nhds pr)] with n hn
    exact (h _ hn ((small n).trans rd)).trans (measureReal_mono
      (fun _ hz => ⟨hz.1,closedBall_subset_ball (small n) hz.2⟩))
  have a := measureReal_sdiff_add_inter (μ := μ) k.measurableSet (measure_ne_top μ (ball x r))
  rw [inter_comm] at a
  linarith

end Matheron.Contact
