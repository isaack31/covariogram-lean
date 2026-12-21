import GridPeriods
import SegmentPeriod

/-! Sweeping along a segment over a nonconstant character period
identifies the corresponding physical integrals. -/
open Set MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary
variable {S : Set ℂ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

private def integralAt (B : Set E) (w : E →L[ℝ] ℂ) := ∫ x in B, Complex.exp (w x)

private theorem integralAt_sweep {B : Set E} (k : IsCompact B) (cv : Convex ℝ B)
    {w : E →L[ℝ] ℂ} {a : E} (nz : w a ≠ 0) (p : Complex.exp (w a) = 1) :
    integralAt (sweep B a 1) w = integralAt B w := by
  refine period_integral (a := a) (μ := volume) k cv w.continuous.cexp ?_ nz p
  intro r x
  rw [map_add,map_smul,Complex.exp_add,mul_comm]

/-- The two unswept terms give a nontrivial entire family. The identity
for the swept bodies only needs to hold after clearing denominators. -/
structure SegmentTest (B : Set E) (S : Set ℂ) (a : ℂ → E) (u : E → ℂ) : Prop where
  test : ∃ (n : ℕ) (F : Fin n → ℂ → ℂ) (w : ℂ → E →L[ℝ] ℂ) (p q : ℂ → ℂ → ℂ),
    (∀ i, Differentiable ℂ (F i)) ∧ (∃ s z, slopeSum F s z ≠ 0) ∧
    ∀ s ∈ S, ∀ z, w z (a s) = z * u (a s) ∧
      slopeSum F s z =
        p s z * (∫ x in -B, Complex.exp (w z x)) - q s z * (∫ x in B, Complex.exp (w z x)) ∧
      p s z * (∫ x in sweep (-B) (a s) 1, Complex.exp (w z x)) =
        q s z * (∫ x in sweep B (a s) 1, Complex.exp (w z x))

variable {B : Set E} {a : ℂ → E} {u v : E → ℂ}

theorem SegmentTest.coordinates (test : SegmentTest B S a u)
    (k : IsCompact B) (cv : Convex ℝ B) : ((u ∘ a) '' S).Countable := by
  obtain ⟨n,F,w,p,q,hf,nz,check⟩ := test.test
  apply countable_period_coordinates hf nz
  intro s hs z ne per
  obtain ⟨axis,eq,van⟩ := check s hs z
  simp only [Function.comp_apply,← axis] at ne per
  change p s z * integralAt (sweep (-B) (a s) 1) (w z) =
    q s z * integralAt (sweep B (a s) 1) (w z) at van
  rw [integralAt_sweep k.neg cv.neg ne per,integralAt_sweep k cv ne per] at van
  exact eq.trans (sub_eq_zero.mpr van)

theorem countable_segment_vectors (k : IsCompact B) (cv : Convex ℝ B)
    (first : SegmentTest B S a u) (second : SegmentTest B S a v)
    (separate : InjOn (fun x => (u x,v x)) (a '' S)) : (a '' S).Countable := by
  refine MapsTo.countable_of_injOn ?_ separate
    ((first.coordinates k cv).prod (second.coordinates k cv))
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨⟨s,hs,rfl⟩,⟨s,hs,rfl⟩⟩

end Matheron.Boundary
