import MomentEndpoints
import ScaleRange

open Set Filter MeasureTheory Matheron.Moments
open scoped Topology
noncomputable section
namespace Matheron.Fibre.Modes.Profile

variable {P Q : Profile} {A B : Set (Base × ℝ)} {a₀ b₀ : ℝ}

private theorem factor (f : Test) (u v : ℂ) :
    horizontal P.D (fun x => Complex.exp u * Complex.exp (v * P.r x)) f =
      Complex.exp u * P.endpoint v f := by
  rw [endpoint,horizontal,horizontal,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)

/-- All moments have the same phase. Applying the triangular test to the
intervals with constant centre now gives a sheared prism over the asymmetric base. -/
theorem EvenMoments.prism (h : P.EvenMoments) (v : Varies P.D P.r)
    (a : Source A) (z : P.c = fun _ => a₀) (H : P.Intervals A 0) : Prism A := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  apply Fibre.prism a
  apply match_of_det a.compact a.convex triangle_body.compact triangle_body.convex
  intro f w
  refine congrFun ((entire_det a.compact f).eq_of_eventuallyEq analyticOnNhd_const
    (z₀ := (1:ℂ)) ?_) w
  filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℂ) ≠ 0)] with t ht
  apply (H.roofs le_rfl a.compact ht).det_zero ht f
  have oz : P.opp.c = fun _ => -a₀ := by funext x; simp [opp,z]
  have swap (s : ℂ) : P.opp.endpoint s f = P.endpoint s (-f) :=
    P.horizontal_opp (fun y => Complex.exp (s*y)) f
  simp only [minors,col,column,modes,z,oz,← neg_mul,factor,swap]
  linear_combination Complex.exp (t*a₀) * Complex.exp (t*↑(-a₀)) * h.exchange v (-2*t) (2*t) f

theorem equal_intervals {k : Kernel} (a : Source A) (b : Source B)
    (z : P.c = fun _ => a₀) (w : Q.c = fun _ => b₀) (u : P.Intervals A 0) (v : Q.Intervals B 0)
    (e : Edges k) (h : ∀ f g, Balance k (P.raw f) (Q.raw g) (P.raw (-f)) (Q.raw (-g))) :
    EqualSlices A ∨ EqualSlices B := by
  by_cases x : Varies P.D P.r
  · by_cases y : Varies Q.D Q.r
    · rcases P.parity_alternative Q x y e h with p|q
      · obtain ⟨l,I,_,s⟩ := p.prism x a z u
        exact .inl ⟨l,I,s⟩
      · obtain ⟨l,I,_,s⟩ := q.prism y b w v
        exact .inr ⟨l,I,s⟩
    · exact .inr (equalSlices_of_not_varies b v le_rfl y)
  · exact .inl (equalSlices_of_not_varies a u le_rfl x)

end Matheron.Fibre.Modes.Profile
