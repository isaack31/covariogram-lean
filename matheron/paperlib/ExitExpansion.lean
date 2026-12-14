import ExitTest

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

namespace Exit
open scoped FourierTransform

theorem expansion (hK : Body K) {f : E → ℝ} (hf : MemLp f 2 (volume.restrict K)) (a : E) :
    energy a (K.indicator f) =
      energy a (unit K) + 2 * (∫ x in K, test K a x * (f x - 1)) +
        energy a (K.indicator (fun x => f x - 1)) := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.compact.measure_lt_top.ne
  let g := fun x => f x - 1
  have mg : MemLp g 2 (volume.restrict K) := hf.sub (memLp_const (1:ℝ))
  rw [← pairing hK mg]
  let I := jump a (unit K)
  let G := jump a (K.indicator g)
  have i : MemLp I 2 := jump_mem (unit_mem hK) a
  have j : MemLp G 2 := jump_mem (indicator_mem hK mg).2 a
  have ii := (memLp_two_iff_integrable_sq i.aestronglyMeasurable).mp i
  have jj := (memLp_two_iff_integrable_sq j.aestronglyMeasurable).mp j
  have ij : Integrable (fun x => I x * G x) := i.integrable_mul j
  have s : Integrable (fun x => I x ^ 2 + 2 * (I x * G x)) := ii.add (ij.const_mul 2)
  have e (x : E) : K.indicator f x = unit K x + K.indicator g x := by
    by_cases hx : x ∈ K <;> simp [hx,unit,g]
  unfold energy
  rw [← integral_const_mul, ← integral_add ii (ij.const_mul 2), ← integral_add s jj]
  apply integral_congr_ae
  filter_upwards with x
  have d : jump a (K.indicator f) x = I x + G x := by
    unfold I G jump
    rw [e x, e (x-a)]
    ring
  rw [d]; ring

theorem remainder (hK : Body K) {f : E → ℝ} (hf : MemLp f 2 (volume.restrict K)) (a : E) :
    0 ≤ energy a (K.indicator f) ∧ energy a (K.indicator f) ≤ 4 * (∫ x in K, f x ^ 2) := by
  refine ⟨integral_nonneg (fun _ => sq_nonneg _), (energy_bound (indicator_mem hK hf).2 a).trans_eq ?_⟩
  rw [← integral_indicator hK.compact.measurableSet]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ K <;> simp [hx]

end Exit

end Matheron
