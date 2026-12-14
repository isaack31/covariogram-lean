import LensTriangle
import LensMaximum
import LensContract

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D S : Set Base} {r : Base → ℝ}

/-- For a triangle the conclusion is stronger than common symmetry. -/
theorem FirstRatio.constant_triangle (h : FirstRatio D r) (k : IsCompact D)
    (full : (interior D).Nonempty) (b : ConcaveOn ℝ D r) (c : ContinuousOn r D)
    (tri : Triangular D) : ∀ x ∈ D, ∀ y ∈ D, r x = r y :=
  (momentEven_of_ratio (j := 1) h k full c).constant_triangle k full b c tri

/-- Each base can satisfy a different one of these geometric conditions.
The contraction clause includes constant scales by taking m = M. -/
def GeometricProfile (D : Set Base) (r : Base → ℝ) : Prop :=
  Triangular D ∨
  (∃ (e : Base ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (o : Base), SphericalLevels D r e o) ∨
  ∃ o, ContractingLevels D r o

/-- Three cases of the planar rigidity theorem from a single ratio. -/
theorem FirstRatio.rigidity
    (h : FirstRatio D r) (k : IsCompact D) (full : (interior D).Nonempty)
    (b : ConcaveOn ℝ D r) (c : ContinuousOn r D)
    (nc : ∃ x ∈ D, ∃ y ∈ D, r x ≠ r y) (cases : GeometricProfile D r) :
    ∃ o, CommonCentre D r o := by
  rcases cases with t|⟨e,o,l⟩|⟨o,l⟩
  · obtain ⟨x,hx,y,hy,ne⟩ := nc
    exact (ne (h.constant_triangle k full b c t x hx y hy)).elim
  · exact ⟨o,h.spherical k b.1 full c e o l⟩
  · exact ⟨o,h.contracting k b.1 full c nc l⟩

theorem PlanarCase.excludes (h : PlanarCase D r) : ¬ GeometricProfile D r := by
  rintro (t|⟨e,o,l⟩|⟨o,l⟩)
  · exact h.not_triangular t
  · exact h.not_spherical e o l
  · exact h.not_contracting o l

local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base} {C F : Set Base} {s : Base → ℝ}

/-- The fixed templates of the selected split need not be centred. -/
theorem product_of_profiles
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (a : AmbiguousSplit K L P Q)
    (ap : ¬ HasCentre ((directions Q).mkQ '' K)) (aq : ¬ HasCentre ((directions P).mkQ '' K))
    (ak : Mean.Balanced K P Q) (al : Mean.Balanced L P Q)
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    (c : Model C) (d : Model F) (H : Sections P p z C r) (J : Sections Q q z F s)
    (cr : ContinuousOn r (p '' P)) (cs : ContinuousOn s (q '' Q))
    (left : GeometricProfile (p '' P) r) (right : GeometricProfile (q '' Q) s) :
    ((∀ x ∈ p '' P, ∀ y ∈ p '' P, r x = r y) ∨
      (∀ x ∈ q '' Q, ∀ y ∈ q '' Q, s x = s y)) ∧ ProductPair K L := by
  obtain ⟨_,_,a⟩ := balanced_alternative hK hL eq bad a ap aq ak al kp kq iz c d H J cr cs
  exact a.resolve_right (fun v => v.elim (fun t => t.excludes left) (fun t => t.excludes right))

/-- With centred templates the result applies to any adapted split
with the two asymmetric projections, without variation assumptions. -/
theorem product_of_centred_profiles
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (a : AmbiguousSplit K L P Q)
    (ap : ¬ HasCentre ((directions Q).mkQ '' K)) (aq : ¬ HasCentre ((directions P).mkQ '' K))
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    (c : Template C) (d : Template F) (H : Sections P p z C r) (J : Sections Q q z F s)
    (cr : ContinuousOn r (p '' P)) (cs : ContinuousOn s (q '' Q))
    (left : GeometricProfile (p '' P) r) (right : GeometricProfile (q '' Q) s) :
    ((∀ x ∈ p '' P, ∀ y ∈ p '' P, r x = r y) ∨
      (∀ x ∈ q '' Q, ∀ y ∈ q '' Q, s x = s y)) ∧ ProductPair K L := by
  have t := planar_alternative hK hL eq bad a ap aq kp kq iz c d H J cr cs
  exact t.resolve_right (fun v => v.elim (fun z => z.excludes left) (fun z => z.excludes right))

end Matheron.Fibre.Modes.Horizontal
