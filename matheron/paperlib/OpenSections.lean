import AngularCells
import Mathlib.MeasureTheory.Measure.Restrict

/-! A common measurable majorant for the near-pole estimates. Only
outer measure bounds for each fixed pole are needed. The centres,
radii and comparisons can all be chosen without measurability. -/
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Matheron.Contact

theorem open_section_hull {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {E : Set (X × (ℂ ⊕ Unit))} {m : ℝ≥0∞}
    (small : ∀ w, μ {x | (x,w) ∈ E} ≤ m) :
    ∃ H : Set (X × (ℂ ⊕ Unit)), MeasurableSet H ∧ (∀ w, μ {x | (x,w) ∈ H} ≤ m) ∧
      ∀ x, ∀ w ∈ interior {w : ℂ | (x,Sum.inl w) ∈ E}, (x,Sum.inl w) ∈ H := by
  obtain ⟨B,hc,_,hb⟩ := TopologicalSpace.exists_countable_basis ℂ
  let : Countable B := hc.to_subtype
  let A (b : B) : Set X := {x | ∀ w ∈ b.val, (x,Sum.inl w) ∈ E}
  let U (b : B) : Set (ℂ ⊕ Unit) := Sum.inl '' b.val
  let H := ⋃ b : B, (toMeasurable μ (A b)) ×ˢ U b
  refine ⟨H, MeasurableSet.iUnion fun b => (measurableSet_toMeasurable _ _).prod
    (measurableSet_inl_image.mpr (hb.isOpen b.property).measurableSet),?_,?_⟩
  · intro w
    let T := {x | (x,w) ∈ E}
    have cover : ∀ᵐ x ∂μ, ∀ b : B, (x,w) ∈ toMeasurable μ (A b) ×ˢ U b →
        x ∈ toMeasurable μ T := by
      apply ae_all_iff.mpr
      intro b
      by_cases hw : w ∈ U b
      · have sub : A b ⊆ T := by
          obtain ⟨z,hz,rfl⟩ := hw
          exact fun _ hx => hx z hz
        have inc : ∀ᵐ x ∂μ, x ∈ toMeasurable μ (A b) → x ∈ toMeasurable μ T := by
          apply ae_imp_of_ae_restrict
          rw [Measure.restrict_toMeasurable (measure_ne_top μ (A b))]
          apply (ae_restrict_iff (measurableSet_toMeasurable μ T)).mpr
          exact Eventually.of_forall fun _ hx => subset_toMeasurable μ T (sub hx)
        exact inc.mono fun _ hx h => hx h.1
      · exact Eventually.of_forall fun _ h => (hw h.2).elim
    refine (measure_mono_ae (t := toMeasurable μ T) ?_).trans ?_
    · filter_upwards [cover] with x hx h
      obtain ⟨b,hb⟩ := mem_iUnion.mp h
      exact hx b hb
    · rw [measure_toMeasurable]
      exact small w
  · intro x w hw
    obtain ⟨b,hb,hw,sub⟩ := hb.exists_subset_of_mem_open hw isOpen_interior
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,subset_toMeasurable μ _ (show x ∈ A ⟨b,hb⟩ from
      fun z h => show z ∈ {w : ℂ | (x,Sum.inl w) ∈ E} from interior_subset (sub h)),w,hw,rfl⟩

end Matheron.Contact
