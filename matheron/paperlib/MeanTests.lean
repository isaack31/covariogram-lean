import RateSigns
import RateCompact

open Filter Set Metric MeasureTheory
open scoped Topology NNReal RealInnerProductSpace
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K L : Set E} {F A B a b : C(E,ℝ)} {s : ℕ → Scales}
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Passing to the same finite means preserves all the odd tests. -/
theorem ExitTests.mean {hK : Body K} (h : ExitTests hK μ ν F) (grad : GradientIn K F)
    (hs : Scales.Escapes s) (ha : ∀ x, Tendsto (fun n => (s n).rate F x) atTop (𝓝 (a x)))
    (ψ : C(E,ℝ)) (odd : Antisymmetric ψ) :
    areaTest ν (ψ * a) = areaTest μ (ψ * hK.support 0) := by
  obtain ⟨R,lip⟩ := grad.lipschitz hK
  obtain ⟨M,hM⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    ψ.continuous.continuousOn
  have ae := ae_restrict_mem (μ := ν) (isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet
  have ht : Tendsto (fun n => areaTest ν (ψ * (s n).rate F)) atTop
      (𝓝 (areaTest ν (ψ * a))) := by
    apply tendsto_integral_of_dominated_convergence
      (μ := ν.restrict (sphere (0 : E) 1)) (F := fun n => ⇑(ψ * (s n).rate F)) (f := ⇑(ψ * a))
      (fun _ => M * R) (fun n => (ψ * (s n).rate F).continuous.aestronglyMeasurable)
      (integrable_const _)
    · intro n
      filter_upwards [ae] with u hu
      rw [ContinuousMap.mul_apply,norm_mul]
      have r : ‖(s n).rate F u‖ ≤ R := by
        have d := ((s n).rate_lipschitz lip).dist_le_mul u 0
        rw [Scales.rate_zero,dist_zero_right,show dist u 0 = 1 from hu,mul_one] at d
        exact d
      exact mul_le_mul (hM u hu) r (norm_nonneg _) ((norm_nonneg _).trans (hM u hu))
    · filter_upwards with u
      exact (ha u).const_mul (ψ u)
  apply tendsto_nhds_unique ht
  apply (hs.limit (h 0 ψ odd)).congr'
  filter_upwards with n
  exact ((s n).map ((areaTest ν).comp (LinearMap.mul ℝ _ ψ)) (rescale F 0)).symm

theorem ShiftFamily.mean {p : E → E → ℝ} (h : ShiftFamily K A B p) (hK : Body K)
    (hs : Scales.Escapes s) (u : E) :
    Tendsto (fun n => (s n).rate A u + (s n).rate B u) atTop (𝓝 (hK.support 0 u)) := by
  have loss : Tendsto (fun t : ℝ => Real.log (laplace K 0) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have lim := (hK.laplace_limit u).sub loss
  rw [sub_zero] at lim
  apply (hs.limit lim).congr'
  filter_upwards with n
  rw [← ContinuousMap.add_apply,← Scales.rate_add,Scales.rate_apply]
  apply Scales.congr
  intro t _
  rw [h.laplace_eq hK,h.laplace_eq hK,Real.log_exp,Real.log_exp,← sub_div]
  rfl

theorem ShiftPair.ratePair (h : ShiftPair K L A B) (hK : Body K) (hL : Body L)
    (tk : ExitTests hK μ ν (A - reflect B)) (tl : ExitTests hL ν μ (A - B))
    (hs : Scales.Escapes s)
    (ha : ∀ u, Tendsto (fun n => (s n).rate A u) atTop (𝓝 (a u)))
    (hb : ∀ u, Tendsto (fun n => (s n).rate B u) atTop (𝓝 (b u))) :
    RatePair hK hL μ ν a b := by
  obtain ⟨_,_,k,l,_⟩ := h.shifts
  obtain ⟨gk,gl⟩ := h.gradients hK hL
  refine ⟨fun u => tendsto_nhds_unique (k.mean hK hs u) ((ha u).add (hb u)),?_,
    tl.mean gl hs ?_,tk.mean gk hs ?_⟩
  · intro u
    have d := l.mean hL hs u
    simp only [Scales.rate_reflect,reflect_apply] at d
    exact tendsto_nhds_unique d ((ha u).add (hb (-u)))
  · intro u
    simp only [Scales.rate_sub,ContinuousMap.sub_apply]
    exact (ha u).sub (hb u)
  · intro u
    simp only [Scales.rate_sub,Scales.rate_reflect,ContinuousMap.sub_apply,reflect_apply]
    exact (ha u).sub (hb (-u))

end Matheron
