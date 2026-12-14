import PaleyWiener
import LiuFourier

open MeasureTheory Set Metric Filter
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
namespace Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => E →L[ℝ] ℂ

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {K L : Set E} {A B : (E →L[ℝ] ℂ) → ℂ}

/-- The two real inverse families, for all tilts and all shifts, with their
support in the respective bodies and weighted Plancherel identity. -/
theorem Factorization.inverses (hK : Body K) (hL : Body L) (h : Factorization K L A B) :
    ∃ p q, FourierFamily K (coords A) (coords B) p ∧
      FourierFamily L (coords A) (reverseFactor (coords B)) q ∧ WeightIdentity K L p q := by
  obtain ⟨C,hC,hf⟩ := h.compact hK hL paleyWiener
  obtain ⟨p,q,hp,hq⟩ := hf.localize hK hL hC
  exact ⟨p,q,hp,hq,FourierFamily.weight hK hL hp hq hf.realB⟩

/-- Liu, Lu, Sun and Yang, Lemma 3.1(i)–(ii) in dual coordinates.
The complex frequency is 2πξ + ix. Representatives are zero-extended
outside the respective bodies by 'tilted'. -/
theorem factorization_and_inverses (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) :
    ∃ A B p q, Factorization K L A B ∧ FourierFamily K (coords A) (coords B) p ∧
      FourierFamily L (coords A) (reverseFactor (coords B)) q ∧ WeightIdentity K L p q := by
  obtain ⟨A,B,h⟩ := factorization hK hL eq
  obtain ⟨p,q,hp,hq,id⟩ := h.inverses hK hL
  exact ⟨A,B,p,q,h,hp,hq,id⟩

end Matheron.Liu
