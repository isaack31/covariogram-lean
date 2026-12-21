import CapTurn
import PlaneCharts
import Mathlib.Topology.Baire.Lemmas

/-! A finite list for the height of the symmetric difference on every
direction of equal support. Its points need not belong to the difference. -/

open MeasureTheory Set Filter Metric FormalMultilinearSeries
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron.SignedCaps
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {A B C D F : Set E} {u v w x : E} {h : ℝ}

open Matheron.FourRays

def Peaks (A C P : Set E) :=
  ∀ u, H A u = H C u → ∃ p ∈ P, Bound A C u ⟪u,p⟫ ∧
    ∀ d, Bound A C u d → ⟪u,p⟫ ≤ d

theorem finite_peaks (dim : Module.finrank ℝ E = 2) (a : Body A) (c : Body C)
    (diff : A ≠ C) (fin : F.Finite) (sel : Selects F A C) :
    ∃ P : Set E, P.Finite ∧ Peaks A C P := by
  let G := (fun x => -x) '' F
  have fg : G.Finite := fin.image _
  have rev : Selects G C A := by
    intro w
    obtain ⟨f,hf,e⟩ := sel w
    exact ⟨-f,⟨f,hf,rfl⟩,by rw [inner_neg_right,← e,neg_sub]⟩
  let P := insert (0:E) ((⋃ f ∈ F, endpoints C f) ∪ ⋃ f ∈ G, endpoints A f)
  have fp : P.Finite := ((fin.biUnion (fun f _ => finite_endpoints dim C f)).union
    (fg.biUnion (fun f _ => finite_endpoints dim A f))).insert _
  refine ⟨P,fp,fun u same => ?_⟩
  by_cases z : u = 0
  · subst u
    refine ⟨0,mem_insert _ _,⟨by simp,by simp⟩,fun d bd => ?_⟩
    by_contra! h
    apply diff
    exact Subset.antisymm (fun x hx => by
      by_contra xc
      exact h.not_ge (by simpa using bd.1 x hx xc))
      (fun x hx => by
        by_contra xa
        exact h.not_ge (by simpa using bd.2 x hx xa))
  let R := {p ∈ P | ∀ d, Bound A C u d → ⟪u,p⟫ ≤ d}
  have cover (x) (hx : x ∈ A ∧ x ∉ C ∨ x ∈ C ∧ x ∉ A) : ∃ p ∈ R, ⟪u,x⟫ ≤ ⟪u,p⟫ := by
    rcases hx with ⟨xa,xc⟩|⟨xc,xa⟩
    · obtain ⟨f,hf,p,hp,l,b⟩ := dominate dim a c fin sel same z xa xc
      exact ⟨p,⟨mem_insert_of_mem _ (Or.inl (mem_iUnion₂.mpr ⟨f,hf,hp⟩)),b⟩,l⟩
    · obtain ⟨f,hf,p,hp,l,b⟩ := dominate dim c a fg rev same.symm z xc xa
      exact ⟨p,⟨mem_insert_of_mem _ (Or.inr (mem_iUnion₂.mpr ⟨f,hf,hp⟩)),fun d h => b d h.swap⟩,l⟩
  have ne : R.Nonempty := by
    by_contra e
    apply diff
    exact Subset.antisymm (fun x hx => by
      by_contra xc
      obtain ⟨p,hp,_⟩ := cover x (.inl ⟨hx,xc⟩)
      exact e ⟨p,hp⟩)
      (fun x hx => by
        by_contra xa
        obtain ⟨p,hp,_⟩ := cover x (.inr ⟨hx,xa⟩)
        exact e ⟨p,hp⟩)
  obtain ⟨p,hp,mx⟩ := (fp.subset (show R ⊆ P from fun _ h => h.1)).isCompact.exists_isMaxOn
    (f := fun p => ⟪u,p⟫) ne (continuous_const.inner continuous_id).continuousOn
  refine ⟨p,hp.1,⟨?_,?_⟩,hp.2⟩
  · intro x xa xc
    obtain ⟨q,hq,l⟩ := cover x (.inl ⟨xa,xc⟩)
    exact l.trans (mx hq)
  · intro x xc xa
    obtain ⟨q,hq,l⟩ := cover x (.inr ⟨xc,xa⟩)
    exact l.trans (mx hq)

omit [FiniteDimensional ℝ E] in
theorem hull_support (a : Body A) (fin : F.Finite) (e : A = convexHull ℝ F) (u : E) :
    ∃ p ∈ F, H A u = ⟪u,p⟫ := by
  have ne : F.Nonempty := by
    by_contra! h
    have := a.full.mono interior_subset
    simp [e,h] at this
  obtain ⟨p,hp,mx⟩ := fin.isCompact.exists_isMaxOn (f := fun x => ⟪u,x⟫) ne
    (continuous_const.inner continuous_id).continuousOn
  have sub : A ⊆ {x | ⟪u,x⟫ ≤ ⟪u,p⟫} := by
    rw [e]
    exact convexHull_min (fun _ hx => mx hx)
      (convex_halfSpace_le (innerSL ℝ u).toLinearMap.isLinear _)
  obtain ⟨x,hx,eq⟩ := attain a u
  exact ⟨p,hp,le_antisymm (eq.trans_le (sub hx)) (leH a u (e.symm ▸ subset_convexHull ℝ F hp))⟩

omit [FiniteDimensional ℝ E] in
private theorem linear_on_open (a : Body A) {p : E}
    (hu : u ∈ interior {n | H A n = ⟪n,p⟫}) : p ∈ A := by
  obtain ⟨x,hx,e⟩ := attain a u
  have ep : H A u = ⟪u,p⟫ := interior_subset hu
  have ct : Continuous (fun t : ℝ => u + t • (x-p)) := by fun_prop
  have ev := (ct.tendsto 0).eventually (mem_interior_iff_mem_nhds.mp
    (show u + (0:ℝ) • (x-p) ∈ interior {n | H A n = ⟪n,p⟫} by simpa using hu))
  obtain ⟨t,ht,pt⟩ := ((ev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin).exists
  have l := (leH a (u+t • (x-p)) hx).trans_eq ht
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,← e,ep] at l
  have le : ⟪x-p,x-p⟫ ≤ 0 := by
    rw [inner_sub_right]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < t from pt)
    linarith only [l]
  have z := inner_self_eq_zero.mp (le_antisymm le real_inner_self_nonneg)
  exact sub_eq_zero.mp z ▸ hx

/-- Linear pieces on a dense set already force the finite hull. -/
theorem finite_of_selector (a : Body A) (fin : F.Finite)
    (sel : ∀ u, ∃ p ∈ F, H A u = ⟪u,p⟫) : FiniteHull A := by
  let T (p : F) := {u | H A u = ⟪u,(p:E)⟫}
  have := fin.fintype
  have closed (p : F) : IsClosed (T p) :=
    isClosed_eq (a.continuous_support 0) (continuous_id.inner continuous_const)
  have all : ⋃ p, T p = univ := eq_univ_of_forall fun u => by
    obtain ⟨x,hx,eq⟩ := sel u
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,eq⟩
  have den := dense_iUnion_interior_of_closed closed all
  refine ⟨F ∩ A,fin.inter_of_left _,Subset.antisymm ?_ (convexHull_min inter_subset_right a.convex)⟩
  intro x hx
  by_contra no
  obtain ⟨l,r,lt,gt⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((fin.inter_of_left A).isClosed_convexHull ℝ) no
  let v := (InnerProductSpace.toDual ℝ E).symm l
  let O := {u : E | ∀ p ∈ F ∩ A, ⟪u,p⟫ < ⟪u,x⟫}
  have op : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    exact (fin.inter_of_left A).eventually_all.mpr fun p hp =>
      (isOpen_lt (continuous_id.inner (continuous_const (y := p)))
        (continuous_id.inner (continuous_const (y := x)))).mem_nhds (hu p hp)
  have hv : v ∈ O := fun p hp => by
    simpa only [v,InnerProductSpace.toDual_symm_apply] using
      (lt p (subset_convexHull ℝ _ hp)).trans gt
  obtain ⟨u,hu,hit⟩ := den.inter_open_nonempty O op ⟨v,hv⟩
  obtain ⟨p,hp⟩ := mem_iUnion.mp hit
  exact (hu p ⟨p.property,linear_on_open a hp⟩).not_ge
    ((leH a u hx).trans_eq (show H A u = ⟪u,p.val⟫ from interior_subset hp))

end Matheron.SignedCaps
