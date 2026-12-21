import MixedCaps
import ThreeBodies

/-! A planar convolution with three prescribed centres. The other
centre is forced. Only the first input must be a nonpolygon. -/
open Set ConvexBody Matheron.Mean Matheron.FourRays Matheron.Boundary
open scoped Pointwise
noncomputable section
namespace Matheron.Spectrum
variable {A B C D : Figure}

private theorem opposing (a : Nonpolygon A) (c : Nonpolygon C)
    (b : Body (B : Set Plane)) (d : Body (D : Set Plane))
    (sb : -(B : Set Plane) = B) (sd : -(D : Set Plane) = D) (sum : A+B = C+D)
    (prod : ∀ w, Fibre.laplace (A : Set Plane) w * Fibre.laplace (B : Set Plane) w =
      Fibre.laplace (C : Set Plane) w * Fibre.laplace (D : Set Plane) w) :
    (A = C ∧ B = D) ∨ (A = D ∧ B = C) := by
  by_cases fb : FiniteHull (B : Set Plane)
  · by_cases fd : FiniteHull (D : Set Plane)
    · obtain ⟨_,db,ca⟩ := SignedCaps.mixed (by rw [finrank_euclideanSpace_fin]) a.body b c.body d
        (real_product prod) a.infinite fb fd
      exact Or.inl ⟨SetLike.coe_injective (SignedCaps.centred_translation a.body c.body a.sym c.sym ca).symm,
        SetLike.coe_injective (SignedCaps.centred_translation b d sb sd db).symm⟩
    · rcases three_product c (show Nonpolygon D from ⟨d,sd,fd⟩) a b sb sum.symm
        (fun w => (prod w).symm) with ⟨r,s⟩|⟨r,s⟩
      · exact Or.inl ⟨r.symm,s.symm⟩
      · exact Or.inr ⟨s.symm,r.symm⟩
  · exact three_product a ⟨b,sb,fb⟩ c d sd sum prod

/-- All centred pairs with at least one nonpolygon, in product form. -/
theorem centred_product (a : Nonpolygon A)
    (b : Body (B : Set Plane)) (c : Body (C : Set Plane)) (d : Body (D : Set Plane))
    (sb : -(B : Set Plane) = B) (sc : -(C : Set Plane) = C) (sd : -(D : Set Plane) = D)
    (prod : ∀ w, Fibre.laplace (A : Set Plane) w * Fibre.laplace (B : Set Plane) w =
      Fibre.laplace (C : Set Plane) w * Fibre.laplace (D : Set Plane) w) :
    (A = C ∧ B = D) ∨ (A = D ∧ B = C) := by
  have sum := sum_of_product a.body b c d prod
  by_cases fc : FiniteHull (C : Set Plane)
  · have nd : Nonpolygon D := by
      refine ⟨d,sd,fun fd => ?_⟩
      obtain ⟨P,fp,ep⟩ := fc
      obtain ⟨Q,fq,eq⟩ := fd
      have f : FiniteHull ((A : Set Plane) + (B : Set Plane)) := by
        change FiniteHull (↑(A+B) : Set Plane)
        rw [sum,coe_add,ep,eq]
        exact ⟨P+Q,fp.add fq,by rw [convexHull_add]⟩
      exact a.infinite (f.left A.convex B.convex B.isCompact B.nonempty)
    have matchPair := opposing a nd b c sb sc (sum.trans (add_comm _ _))
      (fun w => (prod w).trans (mul_comm _ _))
    exact matchPair.symm
  · exact opposing a ⟨c,sc,fc⟩ b d sb sd sum prod

/-- The competing pair needs only one centred body, which may be
a polygon. Its partner has no prescribed symmetry. -/
theorem centred_cross (a : Nonpolygon A)
    (b : Body (B : Set Plane)) (c : Body (C : Set Plane)) (d : Body (D : Set Plane))
    (sb : -(B : Set Plane) = B) (sc : -(C : Set Plane) = C)
    (same : crossVolume (A : Set Plane) B = crossVolume (C : Set Plane) D) :
    (A = C ∧ B = D) ∨ (A = D ∧ B = C) := by
  obtain ⟨dn,prod,sym⟩ := reflected_product a.body b c d a.sym sb sc same
  have neg : -D = D := SetLike.coe_injective (by simpa only [coe_neg,neg_neg] using sym.symm)
  have matchPair := centred_product a b c dn sb sc sym prod
  rwa [neg] at matchPair

end Matheron.Spectrum
