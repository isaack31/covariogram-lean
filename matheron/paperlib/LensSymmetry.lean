import LensReal

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D S : Set Base} {r : Base → ℝ}


/-- The real Laplace transform detects inclusion here by Fourier
uniqueness applied to the difference of the two indicators. -/
theorem subset_of_real_transform (k : IsCompact D) (b : Convex ℝ D)
    (full : (interior D).Nonempty) (j : IsCompact S)
    (same : ∀ l : RealTest, (∫ x in D, Real.exp (l x)) = ∫ x in S, Real.exp (l x)) :
    D ⊆ S := by
  let T := D ∪ S
  let u := D.indicator (fun _ => (1:ℂ))
  let v := S.indicator (fun _ => (1:ℂ))
  let g (x) := u x - v x
  have t := k.union j
  have i : IntegrableOn g T := by
    have d : IntegrableOn (fun _ => (1:ℂ)) D := integrableOn_const k.measure_lt_top.ne
    have a : IntegrableOn (fun _ => (1:ℂ)) S := integrableOn_const j.measure_lt_top.ne
    exact ((d.integrable_indicator k.measurableSet).sub
      (a.integrable_indicator j.measurableSet)).integrableOn
  have z (f : Test) : horizontal T g f = 0 := by
    refine line_uniqueness (F := horizontal T g) (G := fun _ => 0)
      (entire_horizontal t i) (fun _ _ => analyticAt_const) ?_ f
    intro l
    let w (x) := Complex.exp (liftTest l x)
    have aux (A : Set Base) (h : IsCompact A) (sub : A ⊆ T) :
        (∫ x in T, A.indicator w x) = ↑(∫ x in A, Real.exp (l x)) := by
      rw [setIntegral_indicator h.measurableSet,inter_eq_self_of_subset_right sub]
      simp [w,liftTest,← integral_complex_ofReal,Complex.ofReal_exp]
    have iw : IntegrableOn w T := (show Continuous w by unfold w;fun_prop).continuousOn.integrableOn_compact t
    have id (x) : Complex.exp (liftTest l x)*g x = D.indicator w x - S.indicator w x := by
      by_cases a : x ∈ D <;> by_cases e : x ∈ S <;> simp [g,u,v,w,a,e]
    unfold horizontal
    simp_rw [id]
    rw [integral_sub (iw.indicator k.measurableSet) (iw.indicator j.measurableSet),
      aux D k subset_union_left,aux S j subset_union_right,same l,sub_self]
  suffices inc : interior D ⊆ S by
    have h := closure_minimal inc j.isClosed
    rw [b.closure_interior_eq_closure_of_nonempty_interior full,k.isClosed.closure_eq] at h
    exact h
  intro x hx
  by_contra no
  have eq : (fun _ => (1:ℂ)) =ᶠ[𝓝 x] g := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx,j.isClosed.isOpen_compl.mem_nhds no] with y hy hn
    simp [g,u,v,hy,show y ∉ S from hn]
  exact one_ne_zero ((eq.eq_of_nhds).trans (density_zero t i z
    (interior_mono subset_union_left hx) (continuousAt_const.congr eq)))

theorem symmetric_of_centred_transform (k : IsCompact D) (b : Convex ℝ D)
    (full : (interior D).Nonempty) (o : Base)
    (same : ∀ l : RealTest, (∫ x in D, Real.exp (l (x-o))) =
      ∫ x in D, Real.exp (-l (x-o))) :
    ∀ x, x ∈ D ↔ o+o-x ∈ D := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let S := {x | o+o-x ∈ D}
  have j : IsCompact S := by
    have e : S = (fun x => o+o-x) '' D := Set.ext fun x =>
      ⟨fun h => ⟨o+o-x,h,sub_sub_cancel _ _⟩,by rintro ⟨y,hy,rfl⟩;simpa [S] using hy⟩
    rw [e]
    exact k.image (continuous_const.sub continuous_id)
  have f : D ⊆ S := by
    apply subset_of_real_transform k b full j
    intro l
    have e : (∫ x in S, Real.exp (l x)) = ∫ x in D, Real.exp (l (o+o-x)) := by
      rw [← integral_indicator j.measurableSet,← integral_sub_left_eq_self _ volume (o+o),
        ← integral_indicator k.measurableSet]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ D <;> simp [S,hx]
    have eq (x) : l x = l o + l (x-o) := by rw [map_sub];ring
    have eq' (x) : l (o+o-x) = l o + -l (x-o) := by rw [map_sub,map_sub,map_add];ring
    rw [e]
    calc
      _ = Real.exp (l o) * ∫ x in D, Real.exp (l (x-o)) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun k.measurableSet (fun x _ => by rw [← Real.exp_add,← eq])
      _ = _ := by
        rw [same,← integral_const_mul]
        exact setIntegral_congr_fun k.measurableSet (fun x _ => by rw [← Real.exp_add,← eq'])
  exact fun x => ⟨fun h => f h,fun h => sub_sub_cancel (o+o) x ▸
    (show o+o-(o+o-x) ∈ D from f h)⟩

end Matheron.Fibre.Modes.Horizontal
