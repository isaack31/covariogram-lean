import DilationContacts

/-! Count exceptional shapes, not indices. Distinct indices of a single
shape contribute at most one element to a set of failed tests. -/

open Set Matheron.Boundary Matheron.Mean
open scoped Pointwise
noncomputable section
namespace Matheron.DoubleTilt

variable {I J : Set (Plane × Plane)} {F : Family I} {G : Family J}

def Family.exceptions (F : Family I) (G : Family J) (i : F.idx) :=
  G.sets '' {j | G.sets j ≠ 0 ∧ ¬ ContactAlternative (F.sets i) (G.sets j)}

def Family.ManyFailures (F : Family I) (G : Family J) :=
  ∃ i, F.sets i ≠ 0 ∧ ¬ (F.exceptions G i).Countable

def Family.Isolated (F : Family I) (G : Family J) :=
  ∃ i, F.sets i ≠ 0 ∧ ∀ j, G.sets j ≠ 0 → ¬ ContactAlternative (F.sets i) (G.sets j)

/-- Two rows with countably many exceptions share a neighbour on
an uncountable side. Every vertex on that side must still have an edge. -/
theorem Family.linked_of_few (many : ¬ (range G.sets).Countable)
    (few : ¬ F.ManyFailures G) (edges : ¬ G.Isolated F) : F.Linked G := by
  unfold Family.ManyFailures at few
  unfold Family.Isolated at edges
  push Not at few edges
  intro U V agree i j ni nj
  obtain ⟨k,nk,hk⟩ := edges j nj
  obtain ⟨l,nl,out,out'⟩ : ∃ l, G.sets l ≠ 0 ∧ G.sets l ∉ F.exceptions G i ∧
      G.sets l ∉ F.exceptions G k := by
    by_contra! h
    apply many
    apply (((few i ni).union (few k nk)).insert 0).mono
    rintro _ ⟨l,rfl⟩
    by_cases z : G.sets l = 0
    · exact Or.inl z
    exact Or.inr (or_iff_not_imp_left.mpr (h l z))
  have a : ContactAlternative (F.sets i) (G.sets l) :=
    Classical.byContradiction fun e => out ⟨l,⟨nl,e⟩,rfl⟩
  have b : ContactAlternative (F.sets k) (G.sets l) :=
    Classical.byContradiction fun e => out' ⟨l,⟨nl,e⟩,rfl⟩
  exact (agree i l ni nl a).trans ((agree k l nk nl b).symm.trans (agree k j nk nj hk.swap))

theorem Family.Isolated.many (iso : F.Isolated G) (many : ¬ (range G.sets).Countable) :
    F.ManyFailures G := by
  obtain ⟨i,ni,h⟩ := iso
  refine ⟨i,ni,fun few => many ((few.insert 0).mono ?_)⟩
  rintro _ ⟨j,rfl⟩
  by_cases z : G.sets j = 0
  · exact Or.inl z
  exact Or.inr ⟨j,⟨z,h j z⟩,rfl⟩

theorem CentredGrid.many_failures (grid : CentredGrid F G)
    (left : ¬ (range F.sets).Countable) (right : ¬ (range G.sets).Countable)
    (bad : ¬ (F.Polygonal ∧ G.Polygonal)) :
    F.ManyFailures G ∨ G.ManyFailures F := by
  have varies {A : Set (Plane × Plane)} {D : Family A}
      (h : ¬ (range D.sets).Countable) : ¬ D.Fixed := by
    intro fixed
    apply h
    apply Set.Subsingleton.countable
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact congrArg (fun C : Figure => (C : Set Plane)) (fixed i j)
  by_contra! h
  exact bad (grid.polygonal_of_linked
    (Family.linked_of_few right h.1 (fun iso => h.2 (iso.many left)))
    (varies left) (varies right))

end Matheron.DoubleTilt
