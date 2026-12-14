import DirectPair
import TriangleMix

open Set
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {P Q : Set V} {r : V →ₗ[ℝ] V}

omit [FiniteDimensional ℝ V] in
private theorem cancel_eq (hp : IsCompact P) (vp : Convex ℝ P) (hq : IsCompact Q)
    (nq : Q.Nonempty) {S : Set V} (hs : IsCompact S) (vs : Convex ℝ S)
    (h : P+Q = S+Q) : P = S :=
  Subset.antisymm (cancel_subset hs vs hq nq h.le) (cancel_subset hp vp hq nq h.ge)

/-- The reflected component must contain the triangle. Keeping that
component fixed would identify the triangle with its negative up to translation. -/
private theorem not_fixed (hp : IsCompact P) (np : P.Nonempty)
    (hq : IsCompact Q) (vq : Convex ℝ Q) (b : ¬ HasCentre Q)
    (id : ∀ x, r (r x) = r x) (c : V)
    (eq : P + (-Q) = mirror r '' (P+Q) + {c}) (fix : ∀ x ∈ Q, r x = x) : False := by
  have pr : r '' Q = Q := by
    exact (image_congr fix).trans (image_id _)
  have f : (fun x => r (mirror r x)) = ⇑r := by
    funext x
    rw [mirror_apply,map_sub,map_sub,id,sub_self,sub_zero]
  have z := congrArg (fun S => r '' S) eq
  rw [image_add,image_neg,pr,image_add,image_singleton,image_image,f,image_add,pr] at z
  apply b
  apply centre_of_closed (-r c)
  intro x hx
  have H : -x - r c ∈ Q := by
    refine cancel_subset (C := {-x-r c}) hq vq
      (hp.image r.continuous_of_finiteDimensional) (np.image r) ?_ (mem_singleton _)
    rintro _ ⟨a,ha,y,hy,rfl⟩
    have m : y + -x ∈ r '' P + (-Q) := ⟨_,hy,_,by simpa,rfl⟩
    rw [z] at m
    obtain ⟨u,hu,v,hv,g⟩ := m
    change u+v = y + -x at g
    rw [mem_singleton_iff.mp hv] at g
    change a+y ∈ Q + r '' P
    rw [mem_singleton_iff.mp ha,add_comm Q,show -x-r c+y = u by
      rw [eq_sub_iff_add_eq.mpr g]; abel]
    exact hu
  rwa [show -r c - x = -x - r c by abel]

private theorem fixed_zero (hp : IsCompact P) (vp : Convex ℝ P)
    (hq : IsCompact Q) (nq : Q.Nonempty) (c : V)
    (eq : P + (-Q) = mirror r '' (P+Q) + {c}) (zero : ∀ x ∈ Q, r x = 0) :
    P = mirror r '' P + {c} := by
  have f : mirror r '' Q = -Q := by
    rw [← image_neg_eq_neg]
    apply image_congr
    intro x hx
    rw [mirror_apply,zero _ hx]; simp
  rw [image_add,f,add_right_comm _ (-Q)] at eq
  exact cancel_eq hp vp hq.neg nq.neg
    ((hp.image (mirror r).continuous_of_finiteDimensional).add isCompact_singleton)
    ((vp.linear_image _).add (convex_singleton _)) eq

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {A : Set (X × ℝ)}
local notation "W" => (X × ℝ) × ℝ

/-- The oblique projection obtained from the test is compatible with the
original summand. It kills both test coordinates, irrespective of its rank. -/
theorem remove_triangle (a : Source A)
    (h : Direct (fuse A triangle) (fuse A (-triangle))) :
    ∃ r : W →ₗ[ℝ] W, (∀ x, r (r x) = r x) ∧ (∀ s z : ℝ, r ((0,s),z) = 0) ∧
      Mix r (left ℝ '' A) ∧ ∃ c, left ℝ '' A = mirror r '' (left ℝ '' A) + {c} := by
  rw [fuse_add,fuse_add,image_neg] at h
  obtain ⟨r,id,m,c,eq⟩ := h
  have b := triangle_body
  have hp := a.compact.image (left ℝ).continuous_of_finiteDimensional
  have hq := b.compact.image (right X).continuous_of_finiteDimensional
  have vp := a.convex.linear_image (left ℝ)
  have vq := b.convex.linear_image (right X)
  obtain ⟨_,⟨u,hu,_⟩⟩ := a.full.mono interior_subset
  have np := (show A.Nonempty from ⟨u,hu⟩).image (left ℝ)
  have nq := (b.full.mono interior_subset).image (right X)
  have ma := m.summand hp vp hq nq
  rw [add_comm] at m
  rcases triangle_mix id (m.summand hq vq hp np) with z|f
  · exact ⟨r,id,z,ma,c,fixed_zero hp vp hq nq c eq (by rintro _ ⟨x,_,rfl⟩; exact z _ _)⟩
  have nb : ¬ HasCentre (right X '' triangle) := by
    intro hc
    let j : W →ₗ[ℝ] (ℝ × ℝ) :=
      ((LinearMap.snd ℝ _ _).comp (LinearMap.fst ℝ _ _)).prod (LinearMap.snd ℝ _ _)
    have hx : j '' (right X '' triangle) = triangle := by rw [image_image]; exact image_id _
    exact b.asymmetric (hx ▸ centre_of_map (f := j) hc)
  exact (not_fixed hp np hq vq nb id c eq (by rintro _ ⟨x,_,rfl⟩; exact f _ _)).elim

end Matheron.Fibre
