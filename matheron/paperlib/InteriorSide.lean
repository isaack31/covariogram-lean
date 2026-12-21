import PhysicalPlane

/-! A physical grid cannot be made of segments on both sides.
At least one family has, on a residual set of slopes, a section
with interior in one of the two orientations. -/
open Set Filter MeasureTheory Matheron.Contact Matheron.Liu Matheron.Boundary
  Matheron.Boundary.Endpoint Matheron.Mean
open scoped Topology Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Coords" => ((X₂ × X₂) × X₂)
variable {φ : E ≃L[ℝ] Coords} {K L P Q : Set E} {p q : E}
    {f g : V → ℂ} {k : ℕ → ℕ}
    {I J : Set (X₂ × X₂)} {F : Family I} {G : Family J}

def InteriorSide (F : Family I) : Prop :=
  ∃ S ∈ residual ℝ, S ⊆ F.slopes ∧
    ∀ j l : F.idx, F.slope j ∈ S → F.slope l ∈ S → normal l = -normal j →
      (interior (F.sets j)).Nonempty ∨ (interior (F.sets l)).Nonempty

theorem InteriorSide.slopes (h : InteriorSide F) :
    F.slope '' {i | (interior (F.sets i)).Nonempty} ∈ residual ℝ := by
  obtain ⟨S,hs,sub,good⟩ := h
  apply mem_of_superset hs
  intro x hx
  let j : F.idx := (⟨x,sub hx⟩,⟨1,abs_one⟩)
  let l : F.idx := (⟨x,sub hx⟩,⟨-1,by simp⟩)
  rcases good j l hx hx (by simp [normal,j,l]) with p|p
  · exact ⟨j,p,rfl⟩
  exact ⟨l,p,rfl⟩

theorem InteriorSide.some (h : InteriorSide F) : ∃ i, (interior (F.sets i)).Nonempty := by
  obtain ⟨_,i,hi,_⟩ := (dense_of_mem_residual h.slopes).nonempty
  exact ⟨i,hi⟩

/-- Only the shapes with interior have to form a countable set.
No continuity of the sections in the slope is needed. -/
theorem InteriorSide.uncountable_shape (h : InteriorSide F)
    (few : (F.sets '' {i | (interior (F.sets i)).Nonempty}).Countable) :
    ∃ i, (interior (F.sets i)).Nonempty ∧
      ¬ (F.slope '' {j | F.sets j = F.sets i}).Countable := by
  by_contra! deny
  apply residual_uncountable h.slopes
  have small : ∀ A ∈ F.sets '' {i | (interior (F.sets i)).Nonempty},
      (F.slope '' {j | F.sets j = A}).Countable := by
    rintro _ ⟨i,hi,rfl⟩
    exact deny i hi
  apply (few.biUnion small).mono
  rintro _ ⟨i,hi,rfl⟩
  exact mem_iUnion₂.mpr ⟨_,⟨i,hi,rfl⟩,i,rfl,rfl⟩

/-- A single thin section on the first side is enough to force
the residual conclusion on the other side. -/
def InteriorAlternative (F : Family I) (G : Family J) : Prop :=
  (∀ i, (interior (F.sets i)).Nonempty) ∨ InteriorSide G

private theorem all_interior (h : ∀ i, (interior (F.sets i)).Nonempty) : InteriorSide F :=
  ⟨F.slopes,F.generic,Subset.rfl,fun j _ _ _ _ => Or.inl (h j)⟩

theorem InteriorAlternative.either (h : InteriorAlternative F G) :
    InteriorSide F ∨ InteriorSide G := Or.imp_left all_interior h

section
variable {U : Family (plot (rowMap φ) (fibreMap φ) P p)}

theorem RayGrid.interior_side (rows : RayGrid K f g p q k φ U G)
    (hK : Body K) (fac : Factorization K L f g) (hk : StrictMono k) (hq : q ∈ Q)
    (chart : Chart K (plot (rowMap φ) (fibreMap φ) P p) J φ (p+q))
    (grid : CentredGrid U G) (tracked : Tracked K P Q (rowMap φ) (fibreMap φ) p U)
    (hj : FullPlot J) : InteriorAlternative U G := by
  by_cases full : ∀ i, (interior (U.sets i)).Nonempty
  · exact .inl full
  right
  obtain ⟨i,hi⟩ := not_forall.mp full
  by_cases all : ∀ j, (interior (G.sets j)).Nonempty
  · exact all_interior all
  obtain ⟨j₀,h₀⟩ := not_forall.mp all
  obtain ⟨u,_,ai⟩ := thin_row i hi h₀ (grid.body i j₀)
  obtain ⟨S,hs,sub,regular⟩ := grid.regular_rods hj i u ai
  refine ⟨S,hs,sub,?_⟩
  intro j l hj' hl' opp
  by_contra deny
  have thin := not_or.mp deny
  have side (m : G.idx) (no : ¬ (interior (G.sets m)).Nonempty) :=
    thin_row m no hi (by rw [add_comm]; exact grid.body i m)
  obtain ⟨v,_,bj⟩ := side j thin.1
  obtain ⟨d,_,dl⟩ := side l thin.2
  obtain ⟨a,b,ea,eb,h⟩ := rows
  obtain ⟨_,c,x,_,ex,mc,dc,lc⟩ := tracked i
  have loc : c.x - rowMap φ (p+q) = U.point i := by
    rw [lc q hq,mc,← map_sub,add_sub_add_right_eq_sub,ex]
  have same : (a i).axis = c.axis := by rw [ea,row_axis mc,dc]
  obtain ⟨y,plane⟩ := (h i j).period_rows hK fac hk chart grid i j ai bj mc loc same (eb j)
  obtain ⟨t,off⟩ := (regular j l hj' hl' opp v d bj dl y).exists
  obtain ⟨ne,per,zero⟩ := plane t
  exact off ne per zero

end

theorem InteriorSide.not_rods (h : InteriorSide F) (A : F.idx → X₂)
    (shape : ∀ i, F.sets i = rod (A i)) : False := by
  obtain ⟨i,hi⟩ := h.some
  rw [shape] at hi
  let a := A i
  have pos := vol_pos (show Body (rod a) from ⟨convex_segment _ _,rod_compact a,hi⟩)
  have incl : rod a ⊆ rod a + rod a := fun x hx =>
    ⟨x,hx,0,param.mpr ⟨0,by norm_num,zero_smul _ _⟩,add_zero _⟩
  have up := pos.trans_le (measureReal_mono incl ((rod_compact a).add (rod_compact a)).measure_lt_top.ne)
  simp [rod_area,wedge] at up

theorem no_transverse_segments (h : InteriorSide F ∨ InteriorSide G) :
    ¬ TransverseSegments F G := by
  rintro ⟨A,B,ha,hb,_⟩
  exact h.elim (fun f => f.not_rods A (fun i => (ha i).2))
    (fun g => g.not_rods B (fun j => (hb j).2))

end Matheron.DoubleTilt
