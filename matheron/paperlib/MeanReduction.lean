import MeanSlices
import MeanIntegral

open Set Metric MeasureTheory ConvexBody
open scoped Pointwise Classical
noncomputable section
namespace Matheron.Mean
open Fibre.Modes

namespace Sheets
variable (A : Sheets)

/-- Correction between average area and the area of the average. -/
def offset := (∫ x in A.D, area (A.g x)) - volume.real A.D * area A.mean

theorem row_integral (T : Figure) :
    (∫ x, volume.real (slice A.panel x + (T : Set Plane))) =
      volume.real A.D * area (A.mean + T) + A.offset := by
  have f : (fun x => volume.real (slice A.panel x + (T : Set Plane))) =
      A.D.indicator (fun x => area (A.g x + T)) := by
    funext x
    by_cases h : x ∈ A.D
    · rw [indicator_of_mem h,A.row h,area,coe_add]
    · rw [indicator_of_notMem h,A.empty h]
      simp
  rw [f,integral_indicator A.k.measurableSet]
  obtain ⟨i,e⟩ := A.mixed_integral T
  have t : IntegrableOn (fun _ => area T) A.D := integrableOn_const A.k.measure_lt_top.ne
  have l : IntegrableOn (fun x => area (A.g x) + 2 * mixed (A.g x) T) A.D :=
    A.area_integrable.add (i.const_mul 2)
  simp only [area_sum]
  rw [integral_add l t,
    integral_add A.area_integrable (i.const_mul 2),integral_const_mul,e,setIntegral_const,
    smul_eq_mul,offset]
  ring

theorem volume_grow (T : Figure) :
    volume.real (grow A.panel (T : Set Plane)) =
      volume.real A.D * area (A.mean + T) + A.offset := by
  rw [(slices (grow_compact (J := A.panel) A.graph T.isCompact)).2]
  simp_rw [slice_grow]
  exact A.row_integral T

private theorem marginal {J : Set Panel} (k : IsCompact J) (v : Convex ℝ J) (x : Base) :
    (∫ y, volume.real (slice J x + slice A.panel y)) =
      volume.real A.D * volume.real (slice (grow J (A.mean : Set Plane)) x) +
        (Prod.fst '' J).indicator (fun _ => A.offset) x := by
  rw [slice_grow]
  by_cases hx : x ∈ Prod.fst '' J
  · have ne : (slice J x).Nonempty := by
      obtain ⟨⟨a,w⟩,hw,ha⟩ := hx
      exact ⟨w,by rw [← ha];exact hw⟩
    let T : Figure := ⟨slice J x,slice_convex v x,slice_compact k x,ne⟩
    rw [indicator_of_mem hx,add_comm (slice J x) (A.mean : Set Plane)]
    simp_rw [add_comm (slice J x) (slice A.panel _)]
    exact A.row_integral T
  · have empty : slice J x = ∅ := eq_empty_of_forall_notMem fun w h => hx ⟨(x,w),h,rfl⟩
    simp [empty,hx]

/-- Fubini with one summand replaced by its mean. The correction
depends on J only through its horizontal projection. -/
theorem reduce {J : Set Panel} {K : Set Space} (k : IsCompact J) (v : Convex ℝ J)
    (l : IsCompact K) (rows : ∀ x y, slice K (x,y) = slice J x + slice A.panel y) :
    volume.real K = volume.real A.D * volume.real (grow J (A.mean : Set Plane)) +
      volume.real (Prod.fst '' J) * A.offset := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure (Base × Base)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨i,e⟩ := slices l
  obtain ⟨j,h⟩ := slices (grow_compact k A.mean.isCompact)
  have m := k.image continuous_fst
  have ind : Integrable ((Prod.fst '' J).indicator (fun _ => A.offset)) :=
    (integrable_indicator_iff m.measurableSet).mpr (integrableOn_const m.measure_lt_top.ne)
  rw [Measure.volume_eq_prod] at i
  rw [e,Measure.volume_eq_prod Base Base,integral_prod _ i,h]
  simp_rw [rows,A.marginal k v]
  rw [integral_add (j.const_mul _) ind,integral_const_mul,integral_indicator m.measurableSet,
    setIntegral_const,smul_eq_mul]

end Sheets
end Matheron.Mean
