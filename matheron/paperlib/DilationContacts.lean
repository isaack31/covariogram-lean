import ScaleSampling
import ContactShapes
import LiftFixed
import RadialBodies

/-! A nonpolygonal shape propagates a single template under the
pairwise homothety alternative. The two ways of varying its size
are ruled out by the rank and pole tests, respectively. -/

open Set Matheron.Boundary Matheron.Contact Matheron.Mean Matheron.FourRays
open scoped Pointwise
noncomputable section
namespace Matheron.DoubleTilt

variable {I J : Set (Plane × Plane)} {F : Family I} {G : Family J}
    {P : Figure} {a : F.idx → ℝ} {b : G.idx → ℝ}

def Family.Polygonal (F : Family I) := ∀ i, FiniteHull (F.sets i)

theorem propagate {C D : Figure} (alt : ContactAlternative (C : Set Plane) (D : Set Plane))
    (bad : ¬ FiniteHull (C : Set Plane)) : ∃ t : ℝ, (D : Set Plane) = t • (C : Set Plane) := by
  have inf : ¬ FiniteHull ((C : Set Plane) + (D : Set Plane)) :=
    fun h => bad (h.left C.convex D.convex D.isCompact D.nonempty)
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := alt inf
  have ne : a ≠ 0 := by
    rintro rfl
    apply bad
    rw [ha,zero_smul_set (C.nonempty.add D.nonempty)]
    exact ⟨{0},finite_singleton _,by rw [convexHull_singleton];rfl⟩
  exact ⟨b*a⁻¹,by rw [ha,mul_smul,inv_smul_smul₀ ne,← hb]⟩

theorem positive_scale {C D : Set Plane} (sym : -C = C)
    (eq : ∃ t : ℝ, D = t • C) : ∃ t : ℝ, 0 ≤ t ∧ D = t • C := by
  obtain ⟨t,rfl⟩ := eq
  rcases le_total 0 t with p|p
  · exact ⟨t,p,rfl⟩
  exact ⟨-t,neg_nonneg.mpr p,by rw [neg_smul_set,← smul_set_neg,sym]⟩

/-- One nonzero shape is tested against every shape of the other family. -/
def Family.HasTestRow (F : Family I) (G : Family J) :=
  ∃ i, F.sets i ≠ 0 ∧ ∀ j, ContactAlternative (F.sets i) (G.sets j)

private theorem nonpolygon_across {i : F.idx} {j : G.idx}
    (alt : ContactAlternative (F.sets i) (G.sets j))
    (nz : F.sets i ≠ 0) (bad : ¬ FiniteHull (G.sets j)) : ¬ FiniteHull (F.sets i) := by
  intro fin
  have hull := alt.spread ((F.shape i).nonempty.add (G.shape j).nonempty) nz fin
  rw [add_comm] at hull
  exact bad (hull.left (G.shape j).convex (F.shape i).convex (F.shape i).isCompact
    (F.shape i).nonempty)

/-- Connectivity of the bipartite graph on nonzero entries, stated
by constancy of every two-colouring that agrees across each edge.
Repeated indices are allowed. -/
def Family.Linked (F : Family I) (G : Family J) :=
  ∀ (U : F.idx → Prop) (V : G.idx → Prop),
    (∀ i j, F.sets i ≠ 0 → G.sets j ≠ 0 →
      ContactAlternative (F.sets i) (G.sets j) → (U i ↔ V j)) →
    ∀ i j, F.sets i ≠ 0 → G.sets j ≠ 0 → (U i ↔ V j)

theorem Family.Linked.swap (h : F.Linked G) : G.Linked F := by
  intro U V agree j i nj ni
  exact (h V U (fun k l nk nl alt => (agree l k nl nk alt.swap).symm) i j ni nj).symm

theorem Family.linked_of_cross (row : F.HasTestRow G) (col : G.HasTestRow F) :
    F.Linked G := by
  obtain ⟨r,nr,hr⟩ := row
  obtain ⟨s,ns,hs⟩ := col
  intro U V agree i j ni nj
  exact (agree i s ni ns (hs i).swap).trans
    ((agree r s nr ns (hr s)).symm.trans (agree r j nr nj (hr j)))

private def classOf (P C : Set Plane) :=
  ¬ FiniteHull C ∧ ∃ t : ℝ, C = t • P

private theorem class_across {i : F.idx} {j : G.idx} {T : Set Plane}
    (alt : ContactAlternative (F.sets i) (G.sets j))
    (nz : F.sets i ≠ 0) (h : classOf T (G.sets j)) : classOf T (F.sets i) := by
  obtain ⟨s,hs⟩ := propagate (C := G.shape j) (D := F.shape i) alt.swap h.1
  obtain ⟨t,ht⟩ := h.2
  exact ⟨nonpolygon_across alt nz h.1,s*t,hs.trans (by rw [mul_smul];exact congrArg (s • ·) ht)⟩

private theorem common_template (grid : CentredGrid F G) (link : F.Linked G)
    (right : ¬ G.Fixed) (bad : ¬ F.Polygonal) :
    ∃ (P : Figure) (a : F.idx → ℝ) (b : G.idx → ℝ),
      Body (P : Set Plane) ∧ -(P : Set Plane) = P ∧ ¬ FiniteHull (P : Set Plane) ∧
      (∀ i, 0 ≤ a i ∧ F.sets i = a i • (P : Set Plane)) ∧
      (∀ j, 0 ≤ b j ∧ G.sets j = b j • (P : Set Plane)) := by
  obtain ⟨i,hi⟩ := not_forall.mp bad
  have ni : F.sets i ≠ 0 := by
    intro eq
    exact hi ⟨{0},finite_singleton _,by rw [convexHull_singleton];exact eq⟩
  obtain ⟨j,nj⟩ : ∃ j, G.sets j ≠ 0 := by
    by_contra! h
    exact right fun p q => SetLike.coe_injective ((h p).trans (h q).symm)
  have same := link (fun k => classOf (F.sets i) (F.sets k))
    (fun l => classOf (F.sets i) (G.sets l))
    (fun _ _ nk nl alt => ⟨class_across alt.swap nl,class_across alt nk⟩)
  have first : classOf (F.sets i) (F.sets i) := ⟨hi,1,(one_smul _ _).symm⟩
  have second := (same i j ni nj).mp first
  let P := F.shape i + G.shape j
  have sym : -(P : Set Plane) = P := CentredGrid.symmetry F G i j
  have inf : ¬ FiniteHull (P : Set Plane) := fun h =>
    hi (h.left (F.shape i).convex (G.shape j).convex (G.shape j).isCompact (G.shape j).nonempty)
  obtain ⟨r,pr,hr⟩ := positive_scale (F.symmetric i) second.2
  have sum : (P : Set Plane) = (1+r) • F.sets i := by
    change F.sets i + G.sets j = (1+r) • (F.shape i : Set Plane)
    rw [hr,(F.shape i).convex.add_smul zero_le_one pr,one_smul]
    rfl
  have scale (D : Set Plane) (h : D ≠ 0 → classOf (F.sets i) D) :
      ∃ t : ℝ, 0 ≤ t ∧ D = t • (P : Set Plane) := by
    by_cases z : D = 0
    · exact ⟨0,le_rfl,by rw [zero_smul_set P.nonempty,z]⟩
    obtain ⟨s,hs⟩ := (h z).2
    exact positive_scale sym ⟨s*(1+r)⁻¹,by rw [sum,mul_smul,inv_smul_smul₀ (by positivity),← hs]⟩
  choose a ha using fun k => scale (F.sets k) (fun nk => (same k j nk nj).mpr second)
  choose b hb using fun l => scale (G.sets l) (fun nl => (same i l ni nl).mp first)
  exact ⟨P,a,b,grid.body i j,sym,inf,ha,hb⟩

private theorem infinitely_many_zeros (body : Body (P : Set Plane))
    (sym : -(P : Set Plane) = P) (bad : ¬ FiniteHull (P : Set Plane)) :
    ∃ u, {z | dilation (P : Set Plane) u z = 0}.Infinite := by
  obtain ⟨u,hu⟩ := exists_ne (0:Plane)
  obtain ⟨L,br⟩ := Spectrum.strict_law body sym bad
  have mono : StrictMono (fun n => L.r n u) := by
    apply strictMono_nat_of_lt_succ
    intro n
    apply lt_of_mul_lt_mul_right _ (L.pos u hu).le
    have e := (br (n+1) u hu).1.1
    push_cast at e
    exact (br n u hu).1.2.trans_le (by linarith)
  let z (n : ℕ) := Complex.I * (↑(Real.pi * L.r n u) : ℂ)
  have inj : Function.Injective z := by
    intro n m eq
    exact mono.injective (mul_left_cancel₀ Real.pi_pos.ne'
      (Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero eq)))
  refine ⟨u,(infinite_range_of_injective inj).mono ?_⟩
  rintro _ ⟨n,rfl⟩
  have pos : 0 < L.r n u :=
    pos_of_mul_pos_left (lt_trans (by positivity) (br n u hu).1.1) (L.pos u hu).le
  exact mul_eq_zero_of_right _ ((L.roots u hu _ pos).mpr ⟨n,rfl⟩)

private theorem scale_data (grid : CentredGrid F G) (body : Body (P : Set Plane))
    (ha : ∀ i, 0 ≤ a i ∧ F.sets i = a i • (P : Set Plane))
    (hb : ∀ j, 0 ≤ b j ∧ G.sets j = b j • (P : Set Plane)) :
    (∀ i j, 0 < a i + b j) ∧ ∃ d e, ScaleMatrix F.slope G.slope (P : Set Plane) a b d e := by
  have sum (i j) : F.sets i + G.sets j = (a i + b j) • (P : Set Plane) := by
    rw [(ha i).2,(hb j).2,P.convex.add_smul (ha i).1 (hb j).1]
  refine ⟨fun i j => ?_,?_⟩
  · have nn := add_nonneg (ha i).1 (hb j).1
    have pos := (grid.body i j).laplace_pos 0
    rw [sum,scale_laplace body 0 nn] at pos
    exact nn.lt_of_ne (by intro eq;rw [← eq,zero_pow (by decide : 2 ≠ 0),zero_mul] at pos;exact lt_irrefl _ pos)
  obtain ⟨d,e,m⟩ := grid.polynomials
  refine ⟨d,e,fun u => ?_⟩
  obtain ⟨p,q,dp,dq,fac⟩ := m u
  exact ⟨p,q,dp,dq,fun i j => by rw [← sum,fac]⟩

private theorem repeat_impossible (grid : CentredGrid F G) (body : Body (P : Set Plane))
    (ha : ∀ i, 0 ≤ a i ∧ F.sets i = a i • (P : Set Plane))
    (hb : ∀ j, 0 ≤ b j ∧ G.sets j = b j • (P : Set Plane))
    (varies : ¬ F.Fixed) (small : (range a).Countable) (many : ¬ (range b).Countable)
    (zeros : ∃ u, {z | dilation (P : Set Plane) u z = 0}.Infinite) : False := by
  obtain ⟨r,row⟩ := exists_recurs F.many small
  obtain ⟨i,diff⟩ : ∃ i, a i ≠ a r := by
    by_contra! same
    apply varies
    intro k l
    apply SetLike.coe_injective
    change F.sets k = F.sets l
    rw [(ha k).2,(ha l).2,same k,same l]
  obtain ⟨pos,_,_,grid'⟩ := scale_data grid body ha hb
  obtain ⟨_,roots⟩ := zeros
  exact grid'.no_repeat body pos row diff many roots

private theorem polygonal_left (grid : CentredGrid F G) (link : F.Linked G)
    (left : ¬ F.Fixed) (right : ¬ G.Fixed) : F.Polygonal := by
  by_contra bad
  obtain ⟨P,a,b,body,sym,inf,ha,hb⟩ := common_template grid link right bad
  have zeros := infinitely_many_zeros body sym inf
  by_cases ca : (range a).Countable
  · by_cases cb : (range b).Countable
    · have r := F.repeats_of_countable ((ca.image (fun t => t • (P : Set Plane))).mono
        (by rintro _ ⟨i,rfl⟩;exact ⟨_,mem_range_self i,(ha i).2.symm⟩))
      have s := G.repeats_of_countable ((cb.image (fun t => t • (P : Set Plane))).mono
        (by rintro _ ⟨j,rfl⟩;exact ⟨_,mem_range_self j,(hb j).2.symm⟩))
      exact bad (grid.polygonal r s left right).1
    exact repeat_impossible grid body ha hb left ca cb zeros
  by_cases cb : (range b).Countable
  · exact repeat_impossible grid.swap body hb ha right cb ca zeros
  obtain ⟨pos,_,_,m⟩ := scale_data grid body ha hb
  exact inf (m.polygonal body sym pos ca cb)

theorem CentredGrid.polygonal_of_linked (grid : CentredGrid F G) (link : F.Linked G)
    (left : ¬ F.Fixed) (right : ¬ G.Fixed) : F.Polygonal ∧ G.Polygonal :=
  ⟨polygonal_left grid link left right,polygonal_left grid.swap link.swap right left⟩

theorem CentredGrid.linked_iff_polygonal (grid : CentredGrid F G)
    (left : ¬ F.Fixed) (right : ¬ G.Fixed) :
    F.Linked G ↔ F.Polygonal ∧ G.Polygonal := by
  refine ⟨fun h => grid.polygonal_of_linked h left right,?_⟩
  rintro ⟨hf,hg⟩ U V agree i j ni nj
  apply agree i j ni nj
  intro bad
  obtain ⟨A,fa,ea⟩ := hf i
  obtain ⟨B,fb,eb⟩ := hg j
  exact (bad ⟨A+B,fa.add fb,by rw [ea,eb,convexHull_add]⟩).elim

/-- One row and one column suffice, even when neither family repeats. -/
theorem CentredGrid.polygonal_of_cross (grid : CentredGrid F G)
    (row : F.HasTestRow G) (col : G.HasTestRow F)
    (left : ¬ F.Fixed) (right : ¬ G.Fixed) : F.Polygonal ∧ G.Polygonal :=
  grid.polygonal_of_linked (Family.linked_of_cross row col) left right

def Family.FailedRows (F : Family I) (G : Family J) :=
  ∀ i, F.sets i ≠ 0 → ∃ j, ¬ ContactAlternative (F.sets i) (G.sets j)

theorem CentredGrid.failed_rows (grid : CentredGrid F G)
    (left : ¬ F.Fixed) (right : ¬ G.Fixed) (bad : ¬ (F.Polygonal ∧ G.Polygonal)) :
    F.FailedRows G ∨ G.FailedRows F := by
  by_contra! h
  unfold Family.FailedRows at h
  push Not at h
  exact bad (grid.polygonal_of_cross h.1 h.2 left right)

end Matheron.DoubleTilt
