import FrameCopies
import ContactLaw
import PeriodicContact

/-! Recover opposite face hypotheses on the original residual set
of slopes, including after any nonempty compact convex thickening
for which the reference section has positive area. -/
open Set Filter MeasureTheory Module Matheron.Contact Matheron.Boundary
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Liu

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

variable {K P Q : Set E} {e : Frame} {T : Set Y}
  {q : E →ₗ[ℝ] ↥(commonPlane P Q)}

theorem GenericCopies.boundary_laws (gen : GenericCopies (e '' P) T)
    (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (dim : finrank ℝ (commonPlane P Q) = 2)
    (ker : ∀ z, (e z).1 = 0 ↔ z ∈ directions Q)
    (ret : ∀ z : commonPlane P Q, q z = z)
    (kt : IsCompact T) (nt : T.Nonempty)
    (no : ¬ Splits (K-K)) :
    ∃ S ∈ residual ℝ, ∀ r ∈ S, ∀ b : ℝ, b ≠ 0 →
      let u := b • (unit2 0 + r • unit2 1)
      ∃ s d, ∀ C : Set ↥(commonPlane P Q), IsCompact C → Convex ℝ C → C.Nonempty →
        let J := thickChart P (frameBase e) q C
        let U := frameFibre e q '' T + C
        tightFace J U u s ∧ tightFace J U (-u) d ∧
          (0 < volume.real U → ∃ μ : Measure ↥(frontier U), IsProbabilityMeasure μ ∧
            ∀ w : ↥(commonPlane P Q) →L[ℝ] ℂ, phaseCancels J u s d w →
              (∫ z, Complex.exp (w z) ∂μ) = 0) ∧
          (U.Nontrivial → ∀ (w : ↥(commonPlane P Q) →L[ℝ] ℂ) (a : commonPlane P Q),
            (∀ z ∈ U, 0 < (Complex.exp (w z)).re) → w a ≠ 0 → Complex.exp (w a) = 1 →
            ¬ phaseCancels (thickChart P (frameBase e) q (sweep C a 1)) u s d w) := by
  have kp : LinearMap.ker (frameBase e) = directions Q := SetLike.ext fun z => ker z
  have base := projected_body hK sum k v dq kp
  have fit := fun {C : Set ↥(commonPlane P Q)} (nc : C.Nonempty) => gen.fits k v nt nc q
  obtain ⟨S,hs,copies⟩ := gen
  refine ⟨S,hs,?_⟩
  intro r hr b hb
  obtain ⟨s,plus⟩ := (copies r hr b hb).thick_face base q
  have flipped := copies r hr (-b) (neg_ne_zero.mpr hb)
  rw [neg_smul] at flipped
  obtain ⟨d,minus⟩ := flipped.thick_face base q
  refine ⟨s,d,?_⟩
  intro C kc vc nc
  have ku := (kt.image (frameFibre e q).continuous_of_finiteDimensional).add kc
  have body : Body (Prod.fst '' (thickChart P (frameBase e) q C)) := by
    rw [thick_base nc]
    exact base
  refine ⟨plus C nc,minus C nc,fun area => thick_phase_law hK sum k v dq dim kp ret kc vc nc
    ku area (fit nc) (plus C nc) (minus C nc) no,?_⟩
  intro two w a pos nz period
  exact no_periodic_thickening hK sum k v dq dim kp ret kc vc nc
    ((plus C nc).positive body two pos) ((minus C nc).positive body two pos) nz period

end Matheron.Liu
