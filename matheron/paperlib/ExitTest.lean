import ExitEnergy

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

namespace Exit
open scoped FourierTransform

def unit (K : Set E) := K.indicator (fun _ => (1 : ℝ))

def test (K : Set E) (a x : E) := jump a (unit K) x - jump a (unit K) (x+a)

theorem unit_mem (hK : Body K) : MemLp (unit K) 2 := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.compact.measure_lt_top.ne
  exact (indicator_mem hK (memLp_const (1:ℝ))).2

theorem test_mem (hK : Body K) (a : E) : MemLp (test K a) 2 (volume.restrict K) := by
  have m := jump_mem (unit_mem hK) a
  exact (m.sub (m.comp_measurePreserving (measurePreserving_add_right volume a))).restrict K

open scoped Classical in
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem test_exit (a x : E) (hx : x ∈ K) :
    test K a x = (if x-a ∈ K then 0 else 1) + (if x+a ∈ K then 0 else 1 : ℝ) := by
  classical
  by_cases h : x-a ∈ K <;> by_cases i : x+a ∈ K <;> norm_num [test,jump,unit,hx,h,i]

theorem pairing (hK : Body K) {f : E → ℝ} (hf : MemLp f 2 (volume.restrict K)) (a : E) :
    (∫ x, jump a (unit K) x * jump a (K.indicator f) x) = ∫ x in K, test K a x * f x := by
  let I := jump a (unit K)
  let F := K.indicator f
  have m : MemLp I 2 := jump_mem (unit_mem hK) a
  have r : MemLp F 2 := (indicator_mem hK hf).2
  have i : Integrable (fun x => I x * F x) := m.integrable_mul r
  have j : Integrable (fun x => I x * F (x-a)) :=
    m.integrable_mul (r.comp_measurePreserving (measurePreserving_sub_right volume a))
  have k : Integrable (fun x => I (x+a) * F x) :=
    (m.comp_measurePreserving (measurePreserving_add_right volume a)).integrable_mul r
  have e : (∫ x, I x * F (x-a)) = ∫ x, I (x+a) * F x := by
    simpa only [sub_add_cancel] using
      integral_sub_right_eq_self (μ := volume) (fun x => I (x+a) * F x) a
  change (∫ x, I x * (F x - F (x-a))) = _
  simp_rw [mul_sub]
  rw [integral_sub i j, e, ← integral_sub i k, ← integral_indicator hK.compact.measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ K <;> simp [F, I, hx, test, sub_mul]

theorem energy_bound {f : E → ℝ} (m : MemLp f 2) (a : E) :
    energy a f ≤ 4 * ∫ x, f x ^ 2 := by
  have s := (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mp m
  have n := jump_mem m a
  have h := (memLp_two_iff_integrable_sq n.aestronglyMeasurable).mp n
  have v : Integrable (fun x => f (x-a) ^ 2) := s.comp_sub_right a
  have b : energy a f ≤ ∫ x, 2 * f x ^ 2 + 2 * f (x-a) ^ 2 := by
    refine integral_mono h ((s.const_mul 2).add (v.const_mul 2)) ?_
    intro x
    change (f x - f (x-a))^2 ≤ 2 * f x ^ 2 + 2 * f (x-a) ^ 2
    nlinarith [sq_nonneg (f x + f (x-a))]
  rw [integral_add (s.const_mul 2) (v.const_mul 2),integral_const_mul,integral_const_mul,
    integral_sub_right_eq_self (μ := volume) (fun x => f x ^ 2)] at b
  exact b.trans_eq (by ring)

end Exit

end Matheron
