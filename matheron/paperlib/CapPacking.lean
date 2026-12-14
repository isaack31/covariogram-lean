import CapSelection
import CapShell

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

namespace Caps

private theorem integral_cover {f : E → ℝ} (pos : ∀ x, 0 ≤ f x) {S : Set E}
    (m : MeasurableSet S) (i : IntegrableOn f S volume) (r : Finset E) (D : E → Set E)
    (cov : ∀ x ∈ S, ∃ u ∈ r, x ∈ D u) (ms : ∀ u, MeasurableSet (D u))
    (fi : ∀ u, IntegrableOn f (D u) volume) :
    (∫ x in S, f x) ≤ ∑ u ∈ r, ∫ x in D u, f x := by
  have b (u : E) : Integrable ((D u).indicator f) := (integrable_indicator_iff (ms u)).mpr (fi u)
  simp_rw [← integral_indicator m, ← integral_indicator (ms _)]
  rw [← integral_finsetSum _ (fun u _ => b u)]
  apply integral_mono ((integrable_indicator_iff m).mpr i) (integrable_finsetSum _ (fun u _ => b u))
  intro x
  have p (u : E) (_ : u ∈ r) : 0 ≤ (D u).indicator f x := indicator_nonneg (fun z _ => pos z) _
  by_cases hx : x ∈ S
  · obtain ⟨u,hu,dx⟩ := cov x hx
    rw [indicator_of_mem hx]
    simpa only [indicator_of_mem dx] using Finset.single_le_sum p hu
  · rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg p

theorem packing (hK : Body K) {t : ℝ} (ht : 0 < t) (r : Finset E)
    (unit : ∀ u ∈ r, ‖u‖ = 1)
    (dis : (r : Set E).PairwiseDisjoint (fun u => core (cap hK u t))) :
    (∑ u ∈ r, volume.real (cap hK u t)) ≤
      2 ^ Module.finrank ℝ E * volume.real (shell hK t) := by
  let D := fun u => core (cap hK u t)
  have c (u) : IsCompact (D u) := shrink_compact (compact hK u t) _ _
  have sub : (⋃ u ∈ r, D u) ⊆ shell hK t := by
    intro x hx
    obtain ⟨u,hu,d⟩ := mem_iUnion₂.mp hx
    have e := core_subset (cap_body hK u ht) d
    exact ⟨e.1,u,unit u hu,e.2⟩
  have b := measureReal_mono (μ := volume) sub (shell_compact hK t).measure_lt_top.ne
  rw [measureReal_biUnion_finset dis (fun u _ => (c u).measurableSet)
    (fun u _ => (c u).measure_lt_top.ne)] at b
  simp only [core,shrink_vol _ (by norm_num : (0:ℝ) ≤ 2⁻¹),inv_pow,← Finset.mul_sum] at b
  exact (inv_mul_le_iff₀ (by positivity)).mp b

theorem layer (hK : Body K) {f : E → ℝ} (pos : ∀ x, 0 ≤ f x)
    (hi : IntegrableOn f K volume) {B : ℝ} (hb : 0 ≤ B)
    (bd : ∀ u : E, ∀ t : ℝ, 0 < t →
      (∫ y in cap hK u t, f y) ≤ B * volume.real (cap hK u t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → (∫ y in shell hK t, f y) ≤ C * t := by
  obtain ⟨C,hc,vol⟩ := shell_volume hK
  let n := Module.finrank ℝ E
  let a := (4:ℝ) * 2 ^ n
  have ha : 1 ≤ a := by
    have := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)
    unfold a;linarith
  have pa : 0 < a := lt_of_lt_of_le zero_lt_one ha
  refine ⟨B * a^n * 2^n * C * 2,by positivity,fun t ht => ?_⟩
  obtain ⟨s,unit,cov⟩ := finite_cover hK ht
  have h : 0 < 2*t := by positivity
  obtain ⟨r,rs,dis,c⟩ := selection hK h s
  have p := packing hK h r (fun u hu => unit u (rs hu)) dis
  have cover (x) (hx : x ∈ shell hK t) : ∃ v ∈ r, x ∈ cap hK v (a*(2*t)) := by
    obtain ⟨u,hu,d⟩ := cov x hx
    obtain ⟨v,hv,sub⟩ := c u hu
    exact ⟨v,hv,sub d⟩
  calc
    _ ≤ ∑ v ∈ r, ∫ y in cap hK v (a*(2*t)), f y :=
      integral_cover pos (shell_compact hK t).measurableSet (hi.mono_set (fun _ hx => hx.1))
        r _ cover (fun v => (compact hK v _).measurableSet) (fun _ => hi.mono_set inter_subset_left)
    _ ≤ ∑ v ∈ r, B * (a^n * volume.real (cap hK v (2*t))) :=
      Finset.sum_le_sum (fun v _ => (bd _ _ (by positivity)).trans
        (mul_le_mul_of_nonneg_left (growth hK v _ ha) hb))
    _ ≤ B * (a^n * (2^n * (C * (2*t)))) := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (p.trans (mul_le_mul_of_nonneg_left (vol _ h) (by positivity))) (by positivity)) hb
    _ = _ := by ring

end Caps

end Matheron
