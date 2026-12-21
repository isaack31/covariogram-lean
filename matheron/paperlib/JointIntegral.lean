import PointRows

/-! Fubini in the shared plane, retaining both Laplace normalizers.
The only regularity assumptions on the summands are compactness
and full-dimensional bases. -/
open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise Topology
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {I J : Set (X₂ × Y)} {y : X₂} {v u : X₂}

theorem joint_integral (k : IsCompact I) (l : IsCompact J)
    (bi : Body (Prod.fst '' I)) (bj : Body (Prod.fst '' J)) (u v : X₂) (s t : ℝ) :
    (∫ z in jointBody I J, Real.exp (⟪s • u,z.1.1⟫ + ⟪t • v,z.1.2⟫)) =
    laplace (Prod.fst '' I) (s • u) * laplace (Prod.fst '' J) (t • v) *
      jointArea I J u v s t := by
  let D := Prod.fst '' I
  let B := laplace (Prod.fst '' J) (t • v)
  let a (x : X₂) := volume.real (sliceAt I x)
  let w (x : X₂) := Real.exp ⟪s • u,x⟫
  let F (z : (X₂ × X₂) × Y) := Real.exp (⟪s • u,z.1.1⟫ + ⟪t • v,z.1.2⟫)
  have hc := jointBody_compact k l
  have cf : Continuous F := by unfold F; fun_prop
  have i : Integrable ((jointBody I J).indicator F)
      (((volume : Measure X₂).prod volume).prod volume) :=
    (integrable_indicator_iff hc.measurableSet).mpr (cf.continuousOn.integrableOn_compact hc)
  obtain ⟨int,ident⟩ := inner_formula k l bj v t
  have cw : Continuous w := Real.continuous_exp.comp (innerSL ℝ (s • u)).continuous
  have wa := (slice_area_int k).continuousOn_mul cw.continuousOn bi.compact
  have wg := int.continuousOn_mul cw.continuousOn bi.compact
  change (∫ z in jointBody I J, F z) = _
  rw [Measure.volume_eq_prod,Measure.volume_eq_prod X₂ X₂,← integral_indicator hc.measurableSet,integral_prod _ i,
    integral_prod _ i.integral_prod_left]
  calc
    _ = ∫ x in D, B * (w x * a x + w x * innerGain I J v t x) := by
      rw [← integral_indicator bi.compact.measurableSet]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx,← mul_add,mul_left_comm B,← ident,← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with z
        by_cases h : ((x,y),z) ∈ jointBody I J
        · simp only [indicator_of_mem h,F,Real.exp_add,w]
        simp only [indicator_of_notMem h,mul_zero]
      rw [indicator_of_notMem hx]
      have out (y : X₂) (z : Y) : ((x,y),z) ∉ jointBody I J := by
        rintro ⟨⟨⟨r,b⟩,⟨c,d⟩⟩,⟨h,_⟩,eq⟩
        change ((r,c),d+b) = ((x,y),z) at eq
        exact hx ⟨(r,b),h,(Prod.mk.inj (Prod.mk.inj eq).1).1⟩
      simp only [indicator_of_notMem (out _ _),integral_zero]
    _ = _ := by
      rw [integral_const_mul,integral_add wa wg]
      unfold w B jointArea areaMean meanGain tiltedMean
      have pos := bi.laplace_pos (s • u)
      field_simp

end Matheron.Boundary
