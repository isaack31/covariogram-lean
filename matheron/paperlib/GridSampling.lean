import ConeFamilies

/-! On one slope the polynomial in that slope is constant. Thus a pair
of opposite contacts can replace global multiplicity on that side. -/

open Set Filter Matheron.Boundary Matheron.Liu Matheron.Contact Matheron.Mean
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Z" => (E₆ →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)
local notation "Frame" => (E₆ ≃L[ℝ] (X × EuclideanSpace ℝ (Fin 4)))

open Matheron.FourRays
variable {I J : Set (X × X)} {F : Family I} {G : Family J}

def Family.Comparable (F : Family I) (i k : F.idx) := F.Repeats ∨ F.slope i = F.slope k

/-- Either keep the complete family, or restrict to the common slope
and lower the relevant degree to zero. -/
private theorem samples {i k : F.idx} (h : F.Comparable i k) (e : ℕ) :
    ∃ (S : Set F.idx) (r : ↥S) (e' : ℕ), i ∈ S ∧ k ∈ S ∧
      (∀ m : ℕ, Copies (fun u : ↥S => F.slope u) (fun u => F.sets u) r (m*e'+1)) ∧
      ∀ p : Polynomial ℝ, p.natDegree ≤ e →
        ∃ q : Polynomial ℝ, q.natDegree ≤ e' ∧
          ∀ u : ↥S, p.eval (F.slope u) = q.eval (F.slope u) := by
  classical
  rcases h with ⟨r,rep⟩|eq
  · have all : Recurs (fun u : ↥(univ : Set F.idx) => F.slope u)
        (fun u => F.sets u) ⟨r,mem_univ _⟩ := by
      apply rep.mono
      rintro _ ⟨v,hv,rfl⟩
      exact ⟨⟨v,mem_univ _⟩,hv,rfl⟩
    exact ⟨univ,⟨r,mem_univ _⟩,e,mem_univ _,mem_univ _,fun _ => all.copies _,
      fun p hp => ⟨p,hp,fun _ => rfl⟩⟩
  let S := {u | F.slope i = F.slope u}
  let r : ↥S := ⟨i,rfl⟩
  refine ⟨S,r,0,rfl,eq,fun m => ?_,fun p _ => ?_⟩
  · exact ⟨{r},by simp,by simp,by simp⟩
  · refine ⟨Polynomial.C (p.eval (F.slope i)),by simp,fun u => ?_⟩
    rw [Polynomial.eval_C,show F.slope i = F.slope u from u.property]

namespace CentredGrid

/-- The selected rectangle satisfies the cross identity. Whenever its
two rows and two columns differ, both constituents of the first sum
are finite convex hulls. -/
theorem rectangle (h : CentredGrid F G) {i k : F.idx} {j l : G.idx}
    (a : F.Comparable i k) (b : G.Comparable j l) :
    FourSum (F.sets i) (F.sets k) (G.sets j) (G.sets l) ∧
      (F.shape i ≠ F.shape k → G.shape j ≠ G.shape l →
        FiniteHull (F.sets i) ∧ FiniteHull (G.sets j)) := by
  obtain ⟨d,e,pol⟩ := h.polynomials
  obtain ⟨S,r,e',hi,hk,rx,px⟩ := samples a e
  obtain ⟨T,t,d',hj,hl,ry,py⟩ := samples b d
  let A (u : ↥S) := F.shape u
  let B (v : ↥T) := G.shape v
  have cell (u : ↥S) (v : ↥T) : Body (F.sets u + G.sets v) := h.body u v
  have grid : ContactMatrix (fun u : ↥S => F.slope u) (fun v : ↥T => G.slope v)
      (fun u => F.sets u) (fun v => G.sets v) d' e' := by
    refine .of_forall fun w => ?_
    obtain ⟨p,q,dp,dq,fac⟩ := pol w
    choose p' hp pe using fun u : ↥S => py (p u) (dp u)
    choose q' hq qe using fun v : ↥T => px (q v) (dq v)
    exact ⟨p',q',hp,hq,fun u v =>
      (fac u v).trans (congrArg₂ (· * ·) (pe u v) (qe v u))⟩
  have col := ry 1
  rw [one_mul] at col
  refine ⟨grid.fourSum cell (rx (d'+1)) col ⟨i,hi⟩ ⟨k,hk⟩ ⟨j,hj⟩ ⟨l,hl⟩,?_⟩
  intro ne nf
  have fin : FiniteHull (F.sets i + G.sets j) := by
    by_contra bad
    exact ((grid.nonpolygonal (C := A) (T := B) cell (fun u v => symmetry F G u v)
      (rx (d'+1)) col ⟨i,hi⟩ ⟨k,hk⟩ ⟨j,hj⟩ ⟨l,hl⟩ bad).elim ne nf)
  refine ⟨fin.left (F.shape i).convex (G.shape j).convex (G.shape j).isCompact
    (G.shape j).nonempty,?_⟩
  rw [add_comm] at fin
  exact fin.left (G.shape j).convex (F.shape i).convex (F.shape i).isCompact (F.shape i).nonempty

theorem swap (h : CentredGrid F G) : CentredGrid G F := by
  obtain ⟨d,e,m⟩ := h.polynomials
  refine ⟨fun j i => by rw [add_comm]; exact h.body i j,e,d,fun w => ?_⟩
  obtain ⟨p,q,dp,dq,fac⟩ := m w
  exact ⟨q,p,dq,dp,fun j i => by rw [add_comm,fac,mul_comm]⟩

theorem polygonal_side (h : CentredGrid F G) (r : F.Repeats)
    (varies : ¬ ∀ i k, F.shape i = F.shape k)
    {j l : G.idx} (b : G.Comparable j l) (ne : G.shape j ≠ G.shape l) :
    ∀ i, FiniteHull (F.sets i) := by
  intro i
  obtain ⟨k,hk⟩ := not_forall.mp (show ¬ ∀ k, F.shape i = F.shape k from
    fun eq => varies fun u v => (eq u).symm.trans (eq v))
  exact ((h.rectangle (i := i) (k := k) (.inl r) b).2 hk ne).1

theorem one_corner (h : CentredGrid F G) (c : (corners (base I)).Nonempty)
    (varies : ¬ ∀ i k, F.shape i = F.shape k)
    {j l : G.idx} (opp : G.slope j = G.slope l) (ne : G.shape j ≠ G.shape l) :
    ∀ i, FiniteHull (F.sets i) :=
  h.polygonal_side (F.repeats_at_corner c) varies (Or.inr opp) ne

theorem polygonal (h : CentredGrid F G) (u : F.Repeats) (v : G.Repeats)
    (a : ¬ ∀ i k, F.shape i = F.shape k) (b : ¬ ∀ j l, G.shape j = G.shape l) :
    (∀ i, FiniteHull (F.sets i)) ∧ ∀ j, FiniteHull (G.sets j) := by
  obtain ⟨d,e,pol⟩ := h.polynomials
  have grid : ContactMatrix F.slope G.slope F.sets G.sets d e := .of_forall pol
  obtain ⟨_,r⟩ := u
  obtain ⟨_,s⟩ := v
  exact ((grid.polygon_or_fixed (C := F.shape) (T := G.shape) h.body (symmetry F G)
    (r.copies _) (s.copies _)).resolve_left a).resolve_left b

theorem two_corners (h : CentredGrid F G) (c : (corners (base I)).Nonempty)
    (d : (corners (base J)).Nonempty) (a : ¬ ∀ i k, F.shape i = F.shape k)
    (b : ¬ ∀ j l, G.shape j = G.shape l) :
    (∀ i, FiniteHull (F.sets i)) ∧ ∀ j, FiniteHull (G.sets j) :=
  h.polygonal (F.repeats_at_corner c) (G.repeats_at_corner d) a b

end CentredGrid
end Matheron.DoubleTilt
