import HexConflict
import HexFlip
import SingularRoots
import EdgeLimit
import MaxSide

/-! The finite-ray criterion for every full, centrally symmetric
polygon other than a parallelogram. No hypothesis on the factors
is used beyond the entire factorization. -/
open Set Filter Matheron.Liu Matheron.FourRays
open scoped Real Pointwise Topology
noncomputable section
namespace Matheron.DoubleTilt

local notation "X" => EuclideanSpace ℝ (Fin 2)
namespace Turn

theorem SideFrame.hex_tail {S : Set X} {e : X ≃L[ℝ] (ℝ × ℝ)} {u v : X}
    (f : SideFrame S e u v) (body : Body S) (sym : -S = S)
    (bad : ¬ FourHull S) (shape : e '' S = hex) : SingleTail S := by
  intro F G df dg fact
  obtain ⟨e',g,shape'⟩ := f.flip body shape
  obtain ⟨s,lim⟩ := f.side_limit body sym
  obtain ⟨t,other⟩ := g.side_limit body sym
  have singular := singular_phases body sym bad
  have first := settled body sym lim (f.hex_grid shape (singular _ _)) df dg fact
  have second := settled body sym other (g.hex_grid shape' (singular _ _)) df dg fact
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, r < π/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  obtain ⟨r,⟨⟨hr,lt⟩,a,b⟩,c,_⟩ :=
    (((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and small).and
      first).and second |>.exists
  have rev : ∀ x, exponentialTransform S x = G x * F x := fun x => (fact x).trans (mul_comm _ _)
  rcases a with ev|ev <;> rcases b with od|od
  · exact ⟨F,by simp,v,f.one,cleaned_tail lim fact hr lt
      (merge_parity (P := fun n => Clean v F n r) ev od)⟩
  · exact (no_alternation f body sym shape lim dg df rev hr lt od ev c.symm).elim
  · exact (no_alternation f body sym shape lim df dg fact hr lt od ev c).elim
  exact ⟨G,by simp,v,f.one,cleaned_tail lim rev hr lt
    (merge_parity (P := fun n => Clean v G n r) ev od)⟩

theorem polygon_tail {S : Set X} (body : Body S) (sym : -S = S) (finite : FiniteHull S)
    (bad : ¬ FourHull S) : SingleTail S := by
  obtain ⟨e,u,v,f,cases⟩ := maximal_side body sym finite bad
  rcases cases (singular_phases body sym bad u v) with regular|shape
  · obtain ⟨_,lim⟩ := f.side_limit body sym
    exact single_tail body sym f.one lim regular
  exact f.hex_tail body sym bad shape

end Turn

theorem polygon_ray_test : PolygonRayTest :=
  polygon_test_of_tails fun _ => Turn.polygon_tail

end Matheron.DoubleTilt
