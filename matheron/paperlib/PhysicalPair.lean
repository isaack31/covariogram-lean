import PhysicalField
import LiuInverses

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Surface
variable {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}
local notation "V" => EuclideanSpace ℝ (Fin n)


/-- Data retained for the boundary estimates. The two physical fields
come from the same real inverse families, with opposite second factors. -/
structure PhysicalPair (K L : Set V) where
  A : C(V,ℝ)
  B : C(V,ℝ)
  pair : FourierPair K L A B
  p : V → V → ℝ
  q : V → V → ℝ
  first : ShiftFamily K A B p
  second : ShiftFamily L A (reflect B) q
  weight : WeightIdentity K L p q
  spectra : ∃ α β, FourierFamily K α β p ∧ FourierFamily L α (reverseFactor β) q ∧
    (∀ x, α 0 x = ↑(Real.exp (A x))) ∧ (∀ x, β 0 x = ↑(Real.exp (B x))) ∧
    (∀ ξ x, β (-ξ) x = starRingEnd ℂ (β ξ x))
  left : PhysicalField K p (derivativeField (A-B) (smooth_diff pair.smoothA pair.smoothB))
  right : PhysicalField L q (derivativeField (A-reflect B)
    (smooth_diff pair.smoothA (smooth_reflect pair.smoothB)))

/-- Keep the identification of both potentials with the prescribed
entire factors. This allows one choice of scales for all four tests. -/
theorem physical_fields_for_factors (hK : Body K) (hL : Body L)
    {α β : (V →L[ℝ] ℂ) → ℂ} (h : Liu.Factorization K L α β) :
    ∃ F : PhysicalPair K L, (∀ x, α (Liu.axis x) = ↑(Real.exp (F.A x))) ∧
      (∀ x, β (Liu.axis x) = ↑(Real.exp (F.B x))) := by
  obtain ⟨C,hC,hf⟩ := h.compact hK hL Liu.paleyWiener
  obtain ⟨A,B,pair,ax,bx⟩ := hf.assemble hK hL hC
  obtain ⟨a,b,p,q,ha,hb,herm,k,l⟩ := pair.factors
  have hp := k.shifts hK ha hb
  have hq : ShiftFamily L A (reflect B) q := by
    refine l.shifts hL ha ?_
    intro x
    rw [reverseFactor,neg_zero,hb,reflect_apply]
  have hw := k.weight hK hL l herm
  have hp' : ShiftFamily K A (reflect (reflect B)) p := by
    rwa [show reflect (reflect B) = B by ext x; simp]
  obtain ⟨X⟩ := physical_field hK hL hp hq hw pair.smoothA pair.smoothB
  obtain ⟨Y⟩ := physical_field hL hK hq hp' hw.symm pair.smoothA (smooth_reflect pair.smoothB)
  obtain ⟨_,_,u,_⟩ := hf.localize hK hL hC
  have pos := hf.positive hK u
  refine ⟨⟨A,B,pair,p,q,hp,hq,hw,⟨a,b,k,l,ha,hb,herm⟩,X,Y⟩,?_,?_⟩
  · intro x
    change α (Liu.axis x) = ↑(Real.exp (A x))
    rw [ax,Real.exp_log (pos x).1,hf.realA.real_zero,Liu.coords,Liu.point_zero]
  · intro x
    change β (Liu.axis x) = ↑(Real.exp (B x))
    rw [bx,Real.exp_log (pos x).2,hf.realB.real_zero,Liu.coords,Liu.point_zero]

theorem physical_fields_of_covariogram (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) : Nonempty (PhysicalPair K L) := by
  obtain ⟨_,_,h⟩ := Liu.factorization hK hL eq
  obtain ⟨F,_⟩ := physical_fields_for_factors hK hL h
  exact ⟨F⟩

end Matheron.Surface
