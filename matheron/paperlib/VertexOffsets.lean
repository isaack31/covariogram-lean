import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import MixedPlane
import Mixing

/-! Synchronizing polygon vertices in the mixed comparison. The input
is a covering of translated boundary points and finiteness of the
exceptional points for every two different translations. -/
open Set
namespace Matheron.Spectrum

variable {E : Type*} [AddCommGroup E] {S T X Y : Set E}

/-- Each vertex has some matching vertex, possibly depending on the
point. Two different offsets agree on at most finitely many test points. -/
structure VertexCover (S T X Y : Set E) : Prop where
  many : X.Infinite
  hit : ∀ x ∈ X, ∀ p ∈ S, ∃ q ∈ T, x + (p-q) ∈ Y
  thin : ∀ a b : E, a ≠ b → {x ∈ X | x+a ∈ Y ∧ x+b ∈ Y}.Finite

theorem VertexCover.inclusion (v : VertexCover S T X Y)
    (ne : S.Nonempty) (ft : T.Finite) : ∃ a : E, (fun p => p+a) '' S ⊆ T := by
  have pick (p : E) (hp : p ∈ S) (L : Set E) (sub : L ⊆ X) (inf : L.Infinite) :
      ∃ q ∈ T, {x ∈ L | x+(p-q) ∈ Y}.Infinite := by
    by_contra! h
    apply inf
    refine (ft.biUnion h).subset ?_
    intro x hx
    obtain ⟨q,hq,m⟩ := v.hit x (sub hx) p hp
    exact mem_iUnion₂.mpr ⟨q,hq,hx,m⟩
  obtain ⟨p,hp⟩ := ne
  obtain ⟨q,hq,inf⟩ := pick p hp X Subset.rfl v.many
  refine ⟨-(p-q),image_subset_iff.mpr (fun r hr => ?_)⟩
  obtain ⟨s,hs,more⟩ := pick r hr _ (sep_subset X _) inf
  have eq : p-q = r-s := by
    by_contra bad
    exact more ((v.thin _ _ bad).subset (fun _ hx => ⟨hx.1.1,hx.1.2,hx.2⟩))
  change r + -(p-q) ∈ T
  rwa [eq,← sub_eq_add_neg,sub_sub_cancel]

/-- Opposite coverings force one translation of the entire vertex set.
The two infinite sets of test points are unrelated. -/
theorem VertexCover.translation {X' Y' : Set E} (v : VertexCover S T X Y)
    (w : VertexCover T S X' Y') (fs : S.Finite) (ft : T.Finite)
    (ns : S.Nonempty) (nt : T.Nonempty) : ∃ a : E, (fun p => p+a) '' S = T := by
  obtain ⟨a,ha⟩ := v.inclusion ns ft
  obtain ⟨b,hb⟩ := w.inclusion nt fs
  refine ⟨a,eq_of_subset_of_ncard_le ha ?_ ft⟩
  rw [ncard_image_of_injective _ (add_left_injective a),
    ← ncard_image_of_injective T (add_left_injective b)]
  exact ncard_le_ncard hb fs

open Matheron.Mean
open scoped Pointwise

/-- For convex bodies, passing to hulls recovers the polygon. The
Minkowski support identity then recovers its partner with opposite shift. -/
theorem VertexCover.pair {P Q X₁ Y₁ X₂ Y₂ : Set Plane} {A B C D : Figure}
    (v : VertexCover P Q X₁ Y₁) (w : VertexCover Q P X₂ Y₂)
    (fp : P.Finite) (fq : Q.Finite) (np : P.Nonempty) (nq : Q.Nonempty)
    (bp : (B : Set Plane) = convexHull ℝ P) (dq : (D : Set Plane) = convexHull ℝ Q)
    (sum : A + B = C + D) :
    ∃ a : Plane, (D : Set Plane) = (B : Set Plane) + {a} ∧
      (C : Set Plane) = (A : Set Plane) + {-a} := by
  obtain ⟨a,ha⟩ := v.translation w fp fq np nq
  have db : (D : Set Plane) = (B : Set Plane) + {a} := by
    rw [dq,bp,← ha,← add_singleton,convexHull_add,convexHull_singleton]
  have eq : (A : Set Plane) + (B : Set Plane) = (C : Set Plane) + (D : Set Plane) :=
    congrArg (fun F : Figure => (F : Set Plane)) sum
  rw [db,add_comm (B : Set Plane),← add_assoc] at eq
  have ca : (A : Set Plane) = (C : Set Plane) + {a} :=
    Subset.antisymm
      (Fibre.cancel_subset (C.isCompact.add isCompact_singleton)
        (C.convex.add (convex_singleton _)) B.isCompact B.nonempty eq.subset)
      (Fibre.cancel_subset A.isCompact A.convex B.isCompact B.nonempty eq.symm.subset)
  refine ⟨a,db,?_⟩
  rw [ca,add_assoc,singleton_add_singleton,add_neg_cancel]
  exact (add_zero _).symm

end Matheron.Spectrum
