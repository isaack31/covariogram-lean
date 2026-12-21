import GenericContacts
import LocalBands

/-! Dimension six, with explicit inputs from the two remaining parts of
the argument. The new implications are proved for the selected factors. -/
noncomputable section
namespace Matheron
open scoped Pointwise
open Liu
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Dual₆" => (E₆ →L[ℝ] ℂ)
variable {K L : Set E₆}

theorem Liu.TransformDivisor.unit {f : Dual₆ → ℂ}
    (h : TransformDivisor K f) (hK : Body K) : f 0 ≠ 0 := by
  obtain ⟨g,_,prod⟩ := h
  have e := real_normalizer K 0
  rw [map_zero,prod] at e
  intro z
  rw [z,zero_mul] at e
  exact (Complex.ofReal_ne_zero.mpr (hK.laplace_pos 0).ne') e.symm

/-- The factor on either side has a separated leading form whenever
the corresponding geometric contacts are available. -/
theorem Liu.TransformDivisor.at_contacts {f : Dual₆ → ℂ} {H : Set Dual₆}
    (h : TransformDivisor K f) (hK : Body K) (an : AnalyticOnNhd ℂ f Set.univ)
    (ht : FiniteType f) (uni : UniformExpansion f H) (contacts : MinimumContacts K H) :
    SeparatedTop f H :=
  (contacts.tilts hK).separate hK h an ht (h.unit hK) uni

/-- Sections of the other summand in coordinates adapted to the
kernel of the projection. The common shape can be lower dimensional. -/
def Liu.CommonSections (a : C(E₆,ℝ)) (Q : Set E₆) : Prop :=
  ∃ (e : E₆ ≃L[ℝ] (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4)))
    (T : Set (EuclideanSpace ℝ (Fin 4))),
    (∀ x, (e x).1 = 0 ↔ x ∈ directions (summand a)) ∧
    IsCompact T ∧ Convex ℝ T ∧ T.Nonempty ∧ GenericCopies (e '' Q) T

theorem Liu.CommonSections.contacts {a : C(E₆,ℝ)} {Q : Set E₆}
    (h : CommonSections a Q) (hK : Body K) (sum : K = Q + summand a)
    (k : IsCompact (summand a)) (v : Convex ℝ (summand a)) :
    MinimumContacts K (horizontal a) := by
  obtain ⟨e,T,ker,kt,vt,nt,gen⟩ := h
  exact gen.minimum hK e ker sum k v kt vt nt

theorem classification_six_of_bands (hK : Body K) (hL : Body L)
    (localProof : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ (a b : C(E₆,ℝ)) (f g : Dual₆ → ℂ) (k : ℕ → ℕ),
      PlaneOverlap K L (summand a) (summand b) → Surface.SelectedRates hK hL a b →
      Factorization K L f g → StrictMono k → AxisGrowth f k a → AxisGrowth g k b →
      CenteredGrowth f k a → CenteredGrowth g k b →
      ∃ p ∈ summand a, ∃ q ∈ summand b, LocalBands (recentered f p) a ∧
        LocalBands (recentered g q) b)
    (geometry : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ (a b : C(E₆,ℝ)) (f g : Dual₆ → ℂ) (k : ℕ → ℕ),
      PlaneOverlap K L (summand a) (summand b) → Surface.SelectedRates hK hL a b →
      Factorization K L f g → StrictMono k → AxisGrowth f k a → AxisGrowth g k b →
      ∀ p ∈ summand a, ∀ q ∈ summand b, UniformExpansion (recentered f p) (horizontal a) →
        UniformExpansion (recentered g q) (horizontal b) →
        (CommonSections a (summand b) → SeparatedTop (recentered f p) (horizontal a)) →
        (CommonSections b (summand a) → SeparatedTop (recentered g q) (horizontal b)) →
        Splits (K-K)) :
    (covariogram K = covariogram L ∧ ¬ Equivalent K L) ↔ SixProducts K L := by
  have divA {f g : Dual₆ → ℂ} (F : Factorization K L f g) (p : E₆) :
      TransformDivisor K (recentered f p) :=
    TransformDivisor.recenter ⟨g,F.analyticB,F.left⟩ p
  have divB {f g : Dual₆ → ℂ} (F : Factorization K L f g) (q : E₆) :
      TransformDivisor K (recentered g q) :=
    TransformDivisor.recenter ⟨f,F.analyticA,fun v => (F.left v).trans (mul_comm _ _)⟩ q
  apply classification_six_of_horizontal hK hL
  · intro eq bad a b f g k h r F hk x y hx hy
    obtain ⟨p,hp,q,hq,fp,gq⟩ := localProof eq bad a b f g k h r F hk x y hx hy
    exact ⟨p,hp,q,hq,fp.input (F.typeA.recenter p) (analytic_recentered F.analyticA p)
      ((divA F p).unit hK),gq.input (F.typeB.recenter q) (analytic_recentered F.analyticB q)
      ((divB F q).unit hK)⟩
  · intro eq bad a b f g k h r F hk x y p hp q hq pf pg
    exact geometry eq bad a b f g k h r F hk x y p hp q hq pf pg
      (fun c => (divA F p).at_contacts hK (analytic_recentered F.analyticA p)
        (F.typeA.recenter p) pf (c.contacts hK (h.1.sum.trans (add_comm _ _))
          h.1.left.1 h.1.left.2.1))
      (fun c => (divB F q).at_contacts hK (analytic_recentered F.analyticB q)
        (F.typeB.recenter q) pg (c.contacts hK h.1.sum h.1.right.1 h.1.right.2.1))

end Matheron
