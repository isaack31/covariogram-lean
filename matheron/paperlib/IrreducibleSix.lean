import UniformSections

open Set Module
open scoped Pointwise
noncomputable section
namespace Matheron
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆}

theorem Direct.splits (h : Direct K L) (bad : ¬ Equivalent K L) : Splits K := by
  obtain ⟨r,i,m,c,w⟩ := h
  refine ⟨r,i,?_,?_,m⟩
  · rintro rfl
    apply bad
    right
    refine ⟨c,fun x => ?_⟩
    rw [w,add_singleton,image_image]
    simp only [mirror_apply,LinearMap.zero_apply,sub_zero,zero_sub]
    constructor
    · exact fun hx => ⟨x,hx,by simp [sub_eq_add_neg,add_comm]⟩
    · rintro ⟨y,hy,e⟩
      change -y + c = c - x at e
      rw [add_comm,sub_eq_add_neg] at e
      exact (neg_injective (add_left_cancel e)) ▸ hy
  · rintro rfl
    apply bad
    left
    refine ⟨c,fun x => ?_⟩
    rw [w,add_singleton,image_image]
    simp [mirror_apply]

theorem ProductPair.splits (p : ProductPair K L) (bad : ¬ Equivalent K L) : Splits K := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,k,l⟩ := p
  exact (Direct.of_product k l).splits bad

/-- In dimension six, for an inequivalent partner, a product description
of the pair is equivalent to decomposability of the difference body. -/
theorem productPair_iff_splits (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L) :
    ProductPair K L ↔ Splits (K-K) := by
  refine ⟨fun p => (p.splits bad).difference,fun p => ?_⟩
  obtain ⟨_,_,h⟩ := ranked_split (by decide) hK hL eq bad
  exact (p.direct hK hL eq h.difference (by simp)).productPair hK bad

theorem productPair_of_splits (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L) (p : Splits K) :
    ProductPair K L :=
  (productPair_iff_splits hK hL eq bad).mpr p.difference

theorem four_proper {S : Submodule ℝ E₆} (d : finrank ℝ S = 4) :
    S ≠ ⊥ ∧ S ≠ ⊤ := by
  constructor <;> rintro rfl <;> simp at d

theorem splits_of_translates (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (rank : finrank ℝ (directions Q) = 4)
    (t : TranslatedSections P (directions Q)) : Splits K :=
  t.splits hK sum le_rfl k v (four_proper rank).1 (four_proper rank).2

/-- A common thickening of constant positive area on either summand
suffices. This uses the six-dimensional reduction, not mean symmetry. -/
theorem productPair_of_uniform (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (sum : K = P+Q) (k : IsCompact P) (v : Convex ℝ P) (rank : finrank ℝ (directions Q) = 4)
    (f : UniformVolume P (directions Q)) : ProductPair K L :=
  productPair_of_splits hK hL eq bad (splits_of_translates hK sum k v rank (f.translates k v))

/-- Necessary conditions on any first exception in dimension six. -/
structure IrreducibleOverlap (K L P Q : Set E₆) : Prop where
  plane : PlaneOverlap K L P Q
  common : ¬ Splits (K-K)
  left : ¬ Splits K
  right : ¬ Splits L
  variesP : ¬ UniformVolume P (directions Q)
  variesQ : ¬ UniformVolume Q (directions P)

/-- Keep the prescribed summands, for instance those of a selected factorization. -/
theorem PlaneOverlap.irreducible (u : PlaneOverlap K L P Q) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L) (fail : ¬ ProductPair K L) :
    IrreducibleOverlap K L P Q := by
  have n := mt (productPair_iff_splits hK hL eq bad).mpr fail
  have a : ¬ Splits K := fun p => n p.difference
  have b : ¬ Splits L := fun p => n (u.1.difference.symm ▸ p.difference)
  refine ⟨u,n,a,b,?_,?_⟩
  · exact fun f => fail (productPair_of_uniform hK hL eq bad u.1.sum
      u.1.left.1 u.1.left.2.1 u.2.2.1 f)
  · exact fun f => fail (productPair_of_uniform hK hL eq bad (u.1.sum.trans (add_comm _ _))
      u.1.right.1 u.1.right.2.1 u.2.1 f)

theorem irreducible_six (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (fail : ¬ ProductPair K L) :
    ∃ P Q, IrreducibleOverlap K L P Q := by
  obtain ⟨P,Q,u⟩ := six_frontier hK hL eq bad fail
  exact ⟨P,Q,u.irreducible hK hL eq bad fail⟩

/-- A single-body formulation of the remaining six-dimensional problem. -/
theorem classification_six_iff_difference :
    (∀ K L : Set E₆, Body K → Body L →
      ((covariogram K = covariogram L ∧ ¬ Equivalent K L) ↔ ProductPair K L)) ↔
    (∀ K : Set E₆, Ambiguous K → Splits (K-K)) := by
  constructor
  · rintro h A ⟨a,B,b,eq,bad⟩
    exact (((h A B a b).mp ⟨eq,bad⟩).splits bad).difference
  · intro h A B a b
    refine ⟨?_,ProductPair.ambiguity⟩
    rintro ⟨eq,bad⟩
    exact (productPair_iff_splits a b eq bad).mpr (h A ⟨a,B,b,eq,bad⟩)

end Matheron
