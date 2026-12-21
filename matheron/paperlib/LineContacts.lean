import ThickRigidity
import SharedLines

/-! Cancellation on each line forces one common probability on the
boundary. For parallelograms the two projections cannot both vary. -/
open Set MeasureTheory Module
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {K P Q : Set E} {π₀ : E →ₗ[ℝ] X} {σ : E →ₗ[ℝ] ↥(commonPlane P Q)}
    {C T : Set ↥(commonPlane P Q)} {u : X} {s d : commonPlane P Q}

private theorem shared_aux {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {J : Set (X × Y)} {C T : Set Y} {s d : Y}
    (base : Body (Prod.fst '' J)) (k : IsCompact J) (lines : LineCancellations C J)
    (kt : IsCompact T) (all : fits J T) (plus : tightFace J T u s) (minus : tightFace J T (-u) d)
    {μ : Measure ↥(frontier T)} (prob : IsProbabilityMeasure μ)
    (law : ∀ w : Y →L[ℝ] ℂ, phaseCancels J u s d w → (∫ y, Complex.exp (w y) ∂μ) = 0) :
    SharedLines C T := by
  refine ⟨μ,prob,fun ξ sep => ?_⟩
  obtain ⟨z,hz⟩ := lines u T s d kt all plus minus ξ sep
  have area := hz.template_zero base k kt all plus minus
  have edge := law _ hz
  have eval (y : Y) : (z • (Complex.ofRealCLM.comp ξ)) y = z * ξ y := rfl
  simp_rw [eval] at area edge
  exact ⟨z,area,edge⟩

theorem LineCancellations.shared (lines : LineCancellations C (thickChart P π₀ σ C))
    (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (dim : finrank ℝ (commonPlane P Q) = 2)
    (ker : LinearMap.ker π₀ = directions Q) (ret : ∀ z : commonPlane P Q, σ z = z)
    (kc : IsCompact C) (vc : Convex ℝ C) (nc : C.Nonempty)
    (kt : IsCompact T) (ht : 0 < volume.real T) (all : fits (thickChart P π₀ σ C) T)
    (plus : tightFace (thickChart P π₀ σ C) T u s)
    (minus : tightFace (thickChart P π₀ σ C) T (-u) d)
    (no : ¬ Splits (K-K)) : SharedLines C T := by
  obtain ⟨μ,prob,law⟩ := thick_phase_law hK sum k v dq dim ker ret kc vc nc
    kt ht all plus minus no
  have base : Body (Prod.fst '' (thickChart P π₀ σ C)) := by
    rw [thick_base nc]
    exact projected_body hK sum k v dq ker
  exact shared_aux base (thick_compact k kc) lines kt all plus minus prob law

/-- Only one template is needed, with a possibly different translate
on each of two faces. No initial vanishing frequency is assumed. -/
theorem LineCancellations.split_of_parallelogram
    (lines : LineCancellations C (thickChart P π₀ σ C))
    (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (dim : finrank ℝ (commonPlane P Q) = 2)
    (ker : LinearMap.ker π₀ = directions Q) (ret : ∀ z : commonPlane P Q, σ z = z)
    (kc : IsCompact C) (vc : Convex ℝ C) (nc : C.Nonempty)
    (kt : IsCompact T) (ht : 0 < volume.real T) (all : fits (thickChart P π₀ σ C) T)
    (plus : tightFace (thickChart P π₀ σ C) T u s)
    (minus : tightFace (thickChart P π₀ σ C) T (-u) d)
    (e : ↥(commonPlane P Q) ≃L[ℝ] (ℝ × ℝ)) (c : ℝ × ℝ)
    (shape : (fun y => e y - c) '' T = unitSquare)
    (wide : ∃ p ∈ C, ∃ q ∈ C, (e p).1 ≠ (e q).1)
    (high : ∃ p ∈ C, ∃ q ∈ C, (e p).2 ≠ (e q).2) : Splits (K-K) := by
  by_contra no
  have shared := lines.shared hK sum k v dq dim ker ret kc vc nc kt ht all plus minus no
  exact shared.not_parallelogram kt e c shape wide high

end Matheron.Boundary
