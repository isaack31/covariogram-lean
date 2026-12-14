import HorizontalLink
import HorizontalWidth
import IrreducibleSix

open Set Module MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base} {C F D E : Set Base}
    {r s : Base → ℝ}

private theorem constant_of_not_varies (v : Convex ℝ D) (n : (interior D).Nonempty)
    (c : ContinuousOn r D) (h : ¬ Varies D r) :
    ∀ x ∈ D, ∀ y ∈ D, r x = r y := by
  have cmp (a b) (ha : a ∈ interior D) (hb : b ∈ interior D) : r b ≤ r a := by
    by_contra! hlt
    obtain ⟨w,hw,j⟩ := exists_between hlt
    obtain ⟨z,hz,hz'⟩ := v.interior.isPreconnected.intermediate_value ha hb
      (c.mono interior_subset) ⟨hw.le,j.le⟩
    exact h ⟨a,ha,b,hb,z,hz,hlt.ne,by rw [hz'];exact hw.ne,by rw [hz'];exact j.ne'⟩
  obtain ⟨u,hu⟩ := n
  have inner : EqOn r (fun _ => r u) (interior D) :=
    fun a ha => le_antisymm (cmp u a hu ha) (cmp a u ha hu)
  have whole := inner.of_subset_closure c continuousOn_const interior_subset
    (by rw [v.closure_interior_eq_closure_of_nonempty_interior ⟨u,hu⟩];exact subset_closure)
  exact fun _ hx _ hy => (whole hx).trans (whole hy).symm

theorem Sections.translates (H : Sections P p z C r)
    (kp : LinearMap.ker p = directions Q)
    (dim : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 2)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    (n : P.Nonempty) (flat : ∀ x ∈ p '' P, ∀ y ∈ p '' P, r x = r y) :
    TranslatedSections P (directions Q) := by
  let W := directions P ⊓ directions Q
  let R : W ≃ₗ[ℝ] Base := LinearEquiv.ofInjectiveOfFinrankEq (z.comp W.subtype) iz
    (by simpa [Base,finrank_prod] using dim)
  have translate (x) (hx : x ∈ P) :
      ∃ b : W, sectionAt P W x = {b} + R.symm '' (r (p x) • C) := by
    obtain ⟨b,hb⟩ := (H (p x) (mem_image_of_mem p hx)).2
    have e : R '' sectionAt P W x = {-z x} + planeSection P p z (p x) :=
      sectionAt_chart kp hx z
    rw [hb,← add_assoc,singleton_add_singleton] at e
    refine ⟨R.symm (-z x+b),?_⟩
    have back : R.symm '' (R '' sectionAt P W x) = sectionAt P W x :=
      R.toEquiv.symm_image_image _
    simpa only [back,image_add,image_singleton] using congrArg (fun U : Set Base => R.symm '' U) e
  obtain ⟨a,ha⟩ := n
  obtain ⟨b,hb⟩ := translate a ha
  refine ⟨a,ha,?_⟩
  intro x hx
  obtain ⟨d,hd⟩ := translate x hx
  refine ⟨d-b,?_⟩
  rw [hb,← add_assoc,singleton_add_singleton,sub_add_cancel,hd,
    flat _ (mem_image_of_mem p hx) _ (mem_image_of_mem p ha)]

private theorem projected (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (kp : LinearMap.ker p = directions Q)
    (sp : Function.Surjective p) (ap : ¬ HasCentre ((directions Q).mkQ '' K)) :
    (interior (p '' P)).Nonempty ∧ ¬ HasCentre (p '' P) := by
  have h := projected_source hK sum k v kp sp ap 0
  refine ⟨?_,?_⟩
  · have full := h.full
    rw [image_image] at full
    exact full
  · intro c
    apply h.asymmetric
    have t := centre_of_map (f := LinearMap.inl ℝ Base ℝ) c
    rw [image_image] at t
    exact t

/-- The outstanding planar obstruction, with all geometric hypotheses
derived for the particular base on which the two tests hold. -/
structure PlanarCase (D : Set Base) (r : Base → ℝ) : Prop where
  compact : IsCompact D
  full : (interior D).Nonempty
  asymmetric : ¬ HasCentre D
  nonnegative : ∀ x ∈ D, 0 ≤ r x
  concave : ConcaveOn ℝ D r
  continuous : ContinuousOn r D
  varies : Varies D r
  parity : TwoEven D r

/-- The adapted coordinates already determine the three dimensions. -/
theorem chart_ranks (a : AmbiguousSplit K L P Q)
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (sp : Function.Surjective p) (sq : Function.Surjective q) :
    finrank ℝ (directions P) = 4 ∧ finrank ℝ (directions Q) = 4 ∧
    finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 2 := by
  have rank := a.rank
  have i := p.finrank_range_add_finrank_ker
  have j := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sp,finrank_top,kp] at i
  rw [LinearMap.range_eq_top.mpr sq,finrank_top,kq] at j
  simp only [Base,finrank_prod,finrank_self,finrank_euclideanSpace_fin] at i j rank
  omega

/-- In adapted coordinates, either a scale is constant and the pair is a
product, or one asymmetric base passes both moment tests. -/
theorem planar_alternative
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (a : AmbiguousSplit K L P Q)
    (ap : ¬ HasCentre ((directions Q).mkQ '' K)) (aq : ¬ HasCentre ((directions P).mkQ '' K))
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    (c : Template C) (d : Template F) (H : Sections P p z C r) (J : Sections Q q z F s)
    (cr : ContinuousOn r (p '' P)) (cs : ContinuousOn s (q '' Q)) :
    (((∀ x ∈ p '' P, ∀ y ∈ p '' P, r x = r y) ∨
      (∀ x ∈ q '' Q, ∀ y ∈ q '' Q, s x = s y)) ∧ ProductPair K L) ∨
      PlanarCase (p '' P) r ∨ PlanarCase (q '' Q) s := by
  apply or_iff_not_imp_left.mpr
  intro fail
  obtain ⟨_,_,sp,sq⟩ := summand_chart kp kq iz
  obtain ⟨dp,dq,dim⟩ := chart_ranks a kp kq sp sq
  have sum := a.sum.trans (add_comm _ _)
  obtain ⟨np,bp⟩ := projected hK a.sum a.left.1 a.left.2.1 kp sp ap
  obtain ⟨nq,bq⟩ := projected hK sum a.right.1 a.right.2.1 kq sq aq
  have product := productPair_of_splits hK hL eq bad
  have vr : Varies (p '' P) r := by
    by_contra n
    have same := constant_of_not_varies (a.left.2.1.linear_image p) np cr n
    exact fail ⟨Or.inl same,product (splits_of_translates hK a.sum a.left.1 a.left.2.1 dq
      (H.translates kp dim iz (np.mono interior_subset).of_image same))⟩
  have vs : Varies (q '' Q) s := by
    by_contra n
    have same := constant_of_not_varies (a.right.2.1.linear_image q) nq cs n
    exact fail ⟨Or.inr same,product (splits_of_translates hK sum a.right.1 a.right.2.1 dp
      (J.translates kq (by rw [inf_comm];exact dim) (by rw [inf_comm];exact iz)
        (nq.mono interior_subset).of_image same))⟩
  apply (two_even_of_sections hK hL eq a kp kq iz c d H J cr cs vr vs).imp
  · exact fun t => ⟨a.left.1.image p.continuous_of_finiteDimensional,np,bp,
      fun x hx => (H x hx).1,H.concave c a.left.2.1,cr,vr,t⟩
  · exact fun t => ⟨a.right.1.image q.continuous_of_finiteDimensional,nq,bq,
      fun y hy => (J y hy).1,J.concave d a.right.2.1,cs,vs,t⟩

end Matheron.Fibre.Modes.Horizontal
