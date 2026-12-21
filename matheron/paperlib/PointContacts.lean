import CentredVariation

/-! A planar variation test on the moving section rules out
a fixed point on the other side of a nonsplit contact. -/
open Set MeasureTheory Filter Module Matheron.Liu
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
variable {u : X}

variable {K P Q : Set E} {p : E →ₗ[ℝ] X} {q : E →ₗ[ℝ] ↥(commonPlane P Q)}
    {A : Set ↥(commonPlane P Q)}

private theorem increments {W : Submodule ℝ E} {r : E →ₗ[ℝ] W} {B : Set ↥W}
    (k : IsCompact P) (v : Convex ℝ P) :
    ∀ x ∈ Prod.fst '' (thickChart P p r B),
      ∃ U : Set ↥W, IsCompact U ∧ Convex ℝ U ∧ U.Nonempty ∧
        sliceAt (thickChart P p r B) x = U+B := by
  rintro _ ⟨_,⟨⟨x,b⟩,⟨hx,_⟩,rfl⟩,rfl⟩
  let y := p x
  let V := P ∩ p ⁻¹' {y}
  have cv := p.continuous_of_finiteDimensional
  have kv : IsCompact V := k.inter_right (isClosed_singleton.preimage cv)
  have vv : Convex ℝ V := v.inter ((convex_singleton y).linear_preimage p)
  have nv : V.Nonempty := ⟨x,hx,rfl⟩
  refine ⟨r '' V,kv.image r.continuous_of_finiteDimensional,vv.linear_image r,nv.image _,?_⟩
  ext t
  constructor
  · rintro ⟨⟨z,b⟩,⟨hz,hb⟩,eq⟩
    change (p z,r z+b) = (y,t) at eq
    obtain ⟨px,ry⟩ := Prod.mk.inj eq
    exact ⟨_,⟨z,⟨hz,px⟩,rfl⟩,b,hb,ry⟩
  rintro ⟨_,⟨z,⟨hz,px⟩,rfl⟩,b,hb,rfl⟩
  exact ⟨(z,b),⟨hz,hb⟩,Prod.ext px rfl⟩

theorem LineCancellations.no_variation (lines : LineCancellations A (thickChart P p q A))
    (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (dim : finrank ℝ (commonPlane P Q) = 2)
    (ker : LinearMap.ker p = directions Q) (ret : ∀ z : commonPlane P Q, q z = z)
    (ka : IsCompact A) (va : Convex ℝ A) (na : A.Nonempty)
    {b c : commonPlane P Q}
    (ht : 0 < volume.real A) (all : fits (thickChart P p q A) A)
    (plus : tightFace (thickChart P p q A) A u b)
    (minus : tightFace (thickChart P p q A) A (-u) c)
    (no : ¬ Splits (K-K)) : ¬ VariationTest A := by
  intro test
  have base : Body (Prod.fst '' (thickChart P p q A)) := by
    rw [thick_base na]
    exact projected_body hK sum k v dq ker
  have mass := thick_detectable hK sum k v dq dim ker ret ka va na ht all no
  exact test.exclude lines base (thick_compact k ka) ka na (increments k v)
    all plus minus mass

end Matheron.Boundary
