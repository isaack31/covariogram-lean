import WindowTrace
import Mathlib.Order.Filter.Curry

/-! The order of approximation is explicit. Choose the cutting depth,
then a large box for that depth, then take the section limit. -/
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Matheron.Contact.Tangential
variable {ι : Type*} {l : Filter ι}

abbrev Window (ι : Type*) := ℝ × ℝ × ι

def windows (l : Filter ι) : Filter (Window ι) :=
  (atTop : Filter ℝ).curry ((atTop : Filter ℝ).curry l)

theorem index_limit (l : Filter ι) : Tendsto (fun w : Window ι => w.2.2) (windows l) l := by
  intro s hs
  change ∀ᶠ _ : ℝ in atTop, ∀ᶠ _ : ℝ in atTop, ∀ᶠ i in l, i ∈ s
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => hs

theorem remove_windows {X : Type*} [TopologicalSpace X] {f : ι → X} {x : X}
    (h : Tendsto (fun w : Window ι => f w.2.2) (windows l) (𝓝 x)) :
    Tendsto f l (𝓝 x) := by
  intro s hs
  have e : ∀ᶠ _ : ℝ in atTop, ∀ᶠ _ : ℝ in atTop, ∀ᶠ i in l, f i ∈ s := h hs
  exact e.exists.choose_spec.exists.choose_spec

def averaged (G : ι → Density) (b : ℝ) (t : ι → ℝ) (w : Window ι) : ℂ :=
  let i := w.2.2
  (sample (G i) b (t i) w.1 w.2.1 + sample (G i) b (t i) (w.1+π/b) w.2.1) / 2

variable {G : ι → Density} {d : ChordSides} {c : ℂ} {b T t₀ : ℝ}
    {t : ι → ℝ} {A : ℝ → ℂ}

/-- This limit includes the average of the two sharp boundary terms. -/
theorem TraceAt.averaged (tr : TraceAt l G (fun _ => d.region) c)
    (p : ClosedPhase d.domain d.graph) (hb : 0 < b)
    (f : ImproperProfile d.domain d.graph b A)
    (hT : 0 ≤ T) (bd : ∀ i, |t i| ≤ T) (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (Tangential.averaged G b t) (windows l) (𝓝 (c * A t₀)) := by
  let V (w : Window ι) := c * pairedWave d.domain d.graph b w.1 (t w.2.2)
  have first : Tendsto (fun w => Tangential.averaged G b t w - V w) (windows l) (𝓝 0) := by
    intro s hs
    change ∀ᶠ R : ℝ in atTop, ∀ᶠ M : ℝ in atTop, ∀ᶠ i in l,
      Tangential.averaged G b t (R,M,i) - V (R,M,i) ∈ s
    refine Eventually.of_forall fun R => ?_
    filter_upwards [tr.sharp p hb hT t bd R,tr.sharp p hb hT t bd (R+π/b)] with M h g
    have e := (h.add g).div_const 2
    rw [add_zero,zero_div] at e
    have eq (i : ι) : Tangential.averaged G b t (R,M,i) - V (R,M,i) =
        ((sample (G i) b (t i) R M - c * sharpWave d.domain d.graph b (t i) R) +
        (sample (G i) b (t i) (R+π/b) M - c * sharpWave d.domain d.graph b (t i) (R+π/b))) / 2 := by
      unfold Tangential.averaged V pairedWave
      dsimp only
      ring
    filter_upwards [e.eventually hs] with i hi
    rw [eq]
    exact hi
  have second : Tendsto (fun w : Window ι =>
      pairedWave d.domain d.graph b w.1 (t w.2.2) - A (t w.2.2)) (windows l) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have e := Metric.tendstoUniformlyOn_iff.mp (p.paired_limit hb f T) ε hε
    change ∀ᶠ R : ℝ in atTop, ∀ᶠ _ : ℝ in atTop, ∀ᶠ i in l,
      dist (pairedWave d.domain d.graph b R (t i) - A (t i)) 0 < ε
    filter_upwards [e] with R h
    refine Eventually.of_forall fun _ => Eventually.of_forall fun i => ?_
    rw [dist_zero_right,← dist_eq_norm,dist_comm]
    exact h _ (abs_le.mp (bd i))
  have base := (p.continuous_profile hb f).continuousAt.tendsto.comp (ht.comp (index_limit l))
  have v : Tendsto V (windows l) (𝓝 (c * A t₀)) := by
    simpa only [Function.comp_def,sub_add_cancel,zero_add,V] using (second.add base).const_mul c
  simpa only [sub_add_cancel,zero_add] using first.add v

end Matheron.Contact.Tangential
