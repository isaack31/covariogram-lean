import SupportSummands
import ProductSplit

open Set MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K L : Set E} {a b : C(E, ℝ)}
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Joint limits of the two log factors and the two boundary tests. -/
structure RatePair (hK : Body K) (hL : Body L) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (a b : C(E, ℝ)) : Prop where
  sum : ∀ u, hK.support 0 u = a u + b u
  diff : ∀ u, hL.support 0 u = a u + b (-u)
  first : ∀ ψ : C(E, ℝ), Antisymmetric ψ →
    areaTest μ (ψ * (a - b)) = areaTest ν (ψ * hL.support 0)
  second : ∀ ψ : C(E, ℝ), Antisymmetric ψ →
    areaTest ν (ψ * (a - reflect b)) = areaTest μ (ψ * hK.support 0)

variable [Nontrivial E] {hK : Body K} {hL : Body L}

/-- The sign classes can be read off from the zero widths of the opposite rates. -/
theorem RatePair.comparison (h : RatePair hK hL μ ν a b)
    (ev : EvenTests μ ν) (ha : SublinearRate a) (hb : SublinearRate b) :
    ∃ τ : C(E, ℝ), Comparison μ ν τ ∧
      ∀ u, ‖u‖ = 1 → τ u * (a u + a (-u) + (b u + b (-u))) =
        a u + a (-u) - (b u + b (-u)) := by
  obtain ⟨pos,c,hc⟩ := hK.inball
  let A := a + reflect a
  let B := b + reflect b
  let τ : C(E, ℝ) :=
    ⟨fun u => (A u - B u) / max (A u + B u) (inradius K),
      (A.continuous.sub B.continuous).div
        ((A.continuous.add B.continuous).max continuous_const)
        (fun _ => (pos.trans_le (le_max_right _ _)).ne')⟩
  have wide (u : E) (hu : ‖u‖ = 1) : inradius K ≤ A u + B u := by
    have l := hK.inball_support pos.le hc hu
    have r := hK.inball_support pos.le hc (show ‖-u‖ = 1 by simpa using hu)
    rw [hK.support_recenter] at l r
    rw [inner_neg_left] at r
    change inradius K ≤ hK.support 0 u - _ at l
    change inradius K ≤ hK.support 0 (-u) - _ at r
    rw [h.sum] at l r
    change inradius K ≤ a u + a (-u) + (b u + b (-u))
    linarith
  have e (u : E) (hu : ‖u‖ = 1) : τ u * (A u + B u) = A u - B u := by
    change (A u - B u) / max (A u + B u) (inradius K) * _ = _
    rw [max_eq_left (wide u hu), div_mul_cancel₀ _ (pos.trans_le (wide u hu)).ne']
  refine ⟨τ,⟨?_,?_,?_,?_⟩,e⟩
  · intro u
    simp [τ,A,B,add_comm]
  · intro u hu
    have p := pos.trans_le (wide u hu)
    have z := e u hu
    have aa : 0 ≤ A u := ha.width u
    have bb : 0 ≤ B u := hb.width u
    apply abs_le.mpr
    constructor <;> apply (mul_le_mul_iff_left₀ p).mp <;> linarith
  · apply transfer_of_tests pos _ ev
    · intro ψ odd
      rw [← h.first ψ odd]
      apply integral_congr_ae (μ := μ.restrict (sphere (0 : E) 1))
      filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with u hu
      have z := e u (by simpa [mem_sphere] using hu)
      simp only [A,B,ContinuousMap.add_apply,reflect_apply] at z
      simp only [ContinuousMap.mul_apply,asProfile,profile,h.diff,neg_neg,ContinuousMap.sub_apply,
        ContinuousMap.coe_mk]
      congr 1
      linarith only [z]
    · intro u hu
      rw [h.diff,h.diff,neg_neg]
      convert wide u hu using 1
      simp only [A,B,ContinuousMap.add_apply,reflect_apply]
      ring
  · have rev : EvenTests ν μ := fun f hf => (ev f hf).symm
    apply transfer_of_tests pos _ rev
    · intro ψ odd
      rw [← h.second ψ odd]
      apply integral_congr_ae (μ := ν.restrict (sphere (0 : E) 1))
      filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with u hu
      have z := e u (by simpa [mem_sphere] using hu)
      simp only [A,B,ContinuousMap.add_apply,reflect_apply] at z
      simp only [ContinuousMap.mul_apply,asProfile,profile,h.sum,ContinuousMap.sub_apply,
        ContinuousMap.coe_mk,reflect_apply]
      congr 1
      linarith only [z]
    · intro u hu
      rw [h.sum,h.sum]
      convert wide u hu using 1
      simp only [A,B,ContinuousMap.add_apply,reflect_apply]
      ring

/-- Existence of actual summands. Their orthogonal directions are precisely
the vanishing-width information needed by the coordinate argument. -/
theorem RatePair.split (h : RatePair hK hL μ ν a b)
    (ev : EvenTests μ ν) (ha : SublinearRate a) (hb : SublinearRate b)
    (strict : ∀ p : E, areaTest μ (hK.support p) < areaTest ν (hK.support p) ∧
      areaTest μ (hK.support p) < areaTest ν (reflect (hK.support p))) :
    ∃ U V, CrossContacts K U V ∧ K = summand a + summand b ∧ L = summand a - summand b ∧
      (∀ u ∈ U, ∀ x ∈ summand b, ∀ y ∈ summand b, ⟪u,x⟫ = ⟪u,y⟫) ∧
      (∀ v ∈ V, ∀ x ∈ summand a, ∀ y ∈ summand a, ⟪v,x⟫ = ⟪v,y⟫) := by
  obtain ⟨τ,comp,id⟩ := h.comparison ev ha hb
  let level (s : ℝ) := {u : E | ‖u‖ = 1 ∧ τ u = s}
  have closed (s : ℝ) (u : E) (hu : u ∈ level s) : ‖u‖ = 1 ∧ -u ∈ level s :=
    ⟨hu.1, by simpa using hu.1, (comp.even u).trans hu.2⟩
  have zu (u : E) (hu : u ∈ level 1) : b u + b (-u) = 0 := by
    have e := id u hu.1
    rw [hu.2] at e
    linarith
  have zv (v : E) (hv : v ∈ level (-1)) : a v + a (-v) = 0 := by
    have e := id v hv.1
    rw [hv.2] at e
    linarith
  refine ⟨level 1,level (-1),⟨closed _,closed _,?_,?_⟩,
    hK.sum_of_rates ha hb h.sum, hL.diff_of_rates ha hb h.diff, ?_, ?_⟩
  · intro u hu v hv
    apply hK.contact_of_sum
    change hK.support 0 u + hK.support 0 v ≤ hK.support 0 (u+v)
    rw [h.sum,h.sum,h.sum]
    have x := ha.add (u+v) (-v)
    have y := hb.add (u+v) (-u)
    rw [add_neg_cancel_right] at x
    rw [add_right_comm,add_neg_cancel,zero_add] at y
    linarith only [x,y,zu u hu,zv v hv]
  · intro p
    have gap {u : E} (lt : hK.support p u < hK.support p (-u)) :
        midSupport K u ≠ ⟪u,p⟫ := by
      change supportValue K p u < supportValue K p (-u) at lt
      rw [hK.support_recenter p u,hK.support_recenter p (-u),inner_neg_left] at lt
      unfold midSupport
      linarith
    obtain ⟨s,t⟩ := strict p
    obtain ⟨u,v,hu,hv,up,vn,x,y⟩ := comp.directions _ s t
    exact ⟨⟨u,⟨hu,up⟩,gap x⟩,⟨v,⟨hv,vn⟩,gap y⟩⟩
  · intro u hu x hx y hy
    exact (summand_constant (zu u hu) hx).trans (summand_constant (zu u hu) hy).symm
  · intro v hv x hx y hy
    exact (summand_constant (zv v hv) hx).trans (summand_constant (zv v hv) hy).symm

end Matheron
