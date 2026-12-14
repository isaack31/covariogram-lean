import HorizontalParity
import Mathlib.Analysis.Convex.Measure

open Set Module MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

open Filter Metric
open scoped Topology
variable {D S : Set Base} {g : Base → ℂ} {r : Base → ℝ}

/-- Integrate a weight from the first copy on a translated overlap. -/
def window (D : Set Base) (g : Base → ℂ) (v : Base) :=
  ∫ x in D, {y : Base | y-v ∈ D}.indicator g x

theorem window_continuous (k : IsCompact D) (b : Convex ℝ D)
    (c : ContinuousOn g D) : Continuous (window D g) := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let F (v : Base) := {y : Base | y-v ∈ D}.indicator g
  have i : IntegrableOn g D := c.integrableOn_compact k
  have a (v) : IntegrableOn (F v) D :=
    i.indicator (k.measurableSet.preimage (measurable_id.sub measurable_const))
  apply continuous_iff_continuousAt.mpr
  intro v
  have bd (w : Base) (x : Base) : ‖F w x‖ ≤ ‖g x‖ := by
    by_cases h : x-w ∈ D <;> simp [F,h]
  have ok : ∀ᵐ x ∂volume, x-v ∉ frontier D :=
    (measurePreserving_sub_right volume v).quasiMeasurePreserving.ae
      (show ∀ᵐ x ∂volume, x ∉ frontier D from by
        simpa [ae_iff] using b.addHaar_frontier volume)
  apply tendsto_integral_filter_of_dominated_convergence (F := F) (fun x => ‖g x‖)
    (.of_forall fun w => (a w).aestronglyMeasurable)
    (.of_forall fun w => .of_forall (bd w)) i.norm
  filter_upwards [ae_restrict_of_ae ok] with x hx
  have t : Tendsto (fun w : Base => x-w) (𝓝 v) (𝓝 (x-v)) :=
    tendsto_const_nhds.sub tendsto_id
  apply (tendsto_const_nhds (x := F v x)).congr'
  by_cases h : x-v ∈ D
  · have j : x-v ∈ interior D := by
      by_contra n
      exact hx ⟨subset_closure h,n⟩
    filter_upwards [t.eventually (mem_interior_iff_mem_nhds.mp j)] with w hw
    simp [F,h,show x-w ∈ D from hw]
  · filter_upwards [t.eventually (k.isClosed.isOpen_compl.mem_nhds h)] with w hw
    simp [F,h,show x-w ∉ D from hw]

private theorem inner (k : IsCompact D) (s : D-D ⊆ S) {x : Base} (hx : x ∈ D)
    (g : Base → ℂ) (f : Test) :
    (∫ v in S, Complex.exp (f v) * {y : Base | y-v ∈ D}.indicator g x) =
      Complex.exp (f x) * g x * horizontal D (fun _ => 1) (-f) := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [← integral_sub_left_eq_self _ volume x,horizontal,← integral_indicator k.measurableSet,
        ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    by_cases h : y ∈ D
    · simp [h,sub_eq_add_neg,Complex.exp_add]
      ring
    · simp [h]
  · intro v hv
    have e : x-v ∉ D := fun h => hv (s ⟨x,hx,x-v,h,sub_sub_cancel x v⟩)
    simp [e]

theorem window_transform (k : IsCompact D) (c : ContinuousOn g D)
    (l : IsCompact S) (s : D-D ⊆ S) (f : Test) :
    horizontal S (window D g) f =
      horizontal D g f * horizontal D (fun _ => 1) (-f) := by
  let F (v x : Base) := Complex.exp (f v) * {y : Base | y-v ∈ D}.indicator g x
  have i : Integrable (Function.uncurry F) ((volume.restrict S).prod (volume.restrict D)) := by
    let T := {w : Base × Base | w.2-w.1 ∈ D}
    let G (w : Base × Base) := Complex.exp (f w.1) * g w.2
    have ce : ContinuousOn G (S ×ˢ D) :=
      (f.continuous.comp continuous_fst).cexp.continuousOn.mul
        (c.comp continuous_snd.continuousOn (fun _ h => h.2))
    have me : MeasurableSet T :=
      k.measurableSet.preimage (measurable_snd.sub measurable_fst)
    have e : Function.uncurry F = T.indicator G := by
      funext w
      obtain ⟨v,x⟩ := w
      by_cases h : x-v ∈ D <;> simp [F,Function.uncurry,T,G,h]
    rw [e,Measure.prod_restrict]
    exact (ce.integrableOn_compact (μ := volume.prod volume) (l.prod k)).indicator me
  have start : horizontal S (window D g) f = ∫ v in S, ∫ x in D, F v x := by
    unfold F horizontal window
    simp_rw [integral_const_mul]
  rw [start,integral_integral_swap i,horizontal,← integral_mul_const]
  exact setIntegral_congr_fun k.measurableSet (fun _ hx => inner k s hx g f)

end Matheron.Fibre.Modes.Horizontal
