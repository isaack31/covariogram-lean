import LogGrid
import MeanTests

open Filter Set Metric MeasureTheory
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K L : Set E} {F A B a b : C(E,ℝ)}

/-- A limit along one subsequence of the logarithmic grid. -/
structure GrowthLimit (k : ℕ → ℕ) (F a : C(E,ℝ)) : Prop where
  conv : ∀ u, Tendsto (fun n => (Scales.grid (k n)).rate F u) atTop (𝓝 (a u))
  scale : ∀ t : ℝ, 0 < t → ∀ u, a (t • u) = t * a u

theorem Body.support_scale_pos (hK : Body K) {t : ℝ} (ht : 0 < t) (u : E) :
    hK.support 0 (t • u) = t * hK.support 0 u := by
  change supportValue K 0 (t • u) = t * supportValue K 0 u
  obtain ⟨x,hx,ex,_⟩ := hK.max_support 0 (t • u)
  obtain ⟨y,hy,ey,_⟩ := hK.max_support 0 u
  apply le_antisymm
  · rw [ex,real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hK.le_support 0 _ hx) ht.le
  · rw [ey,← real_inner_smul_left]
    exact hK.le_support 0 _ hy

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Compactness is needed only for the difference of the two factors.
Their sum has a prescribed Laplace limit at every scale. -/
theorem ShiftPair.growth (h : ShiftPair K L A B) (hK : Body K) (hL : Body L) :
    ∃ (k : ℕ → ℕ) (a b : C(E,ℝ)), StrictMono k ∧ GrowthLimit k A a ∧ GrowthLimit k B b := by
  obtain ⟨R,lip⟩ := (h.gradients hK hL).2.lipschitz hL
  obtain ⟨z,k,hk,_,hz⟩ := Scales.extract Scales.grid lip
  have zh := Scales.homogeneous lip hk hz
  obtain ⟨_,_,p,_,_⟩ := h.shifts
  refine ⟨k,(2:ℝ)⁻¹ • (hK.support 0 + z),(2:ℝ)⁻¹ • (hK.support 0 - z),hk,
    ⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro u
    have d := hz u
    simp only [Scales.rate_sub,ContinuousMap.sub_apply] at d
    have l := p.mean hK (Scales.grid_escapes.comp hk) u
    apply ((l.add d).const_mul (2:ℝ)⁻¹).congr'
    filter_upwards with n
    simp only [Function.comp_apply]
    ring
  · intro t ht u
    simp only [ContinuousMap.smul_apply,ContinuousMap.add_apply,smul_eq_mul,
      hK.support_scale_pos ht,zh t ht]
    ring
  · intro u
    have d := hz u
    simp only [Scales.rate_sub,ContinuousMap.sub_apply] at d
    have l := p.mean hK (Scales.grid_escapes.comp hk) u
    apply ((l.sub d).const_mul (2:ℝ)⁻¹).congr'
    filter_upwards with n
    simp only [Function.comp_apply]
    ring
  · intro t ht u
    simp only [ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul,
      hK.support_scale_pos ht,zh t ht]
    ring

end Matheron
