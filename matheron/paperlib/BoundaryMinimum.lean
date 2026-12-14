import BoundaryArea
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.MeasureTheory.Measure.Support

open Set Module MeasureTheory
open scoped Pointwise Topology ENNReal
noncomputable section
namespace Matheron.Boundary
variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {P : Set E} {W : Submodule ℝ E} {T : Set W}

/-- Upper semicontinuity of the thickened section volume. Compactness
controls all the points of a nearby fibre at once. -/
theorem compact_superlevel (k : IsCompact P) (kt : IsCompact T) (c : ℝ) :
    IsCompact {x | x ∈ P ∧ c ≤ area P T x} := by
  refine k.of_isClosed_subset ?_ (fun _ h => h.1)
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  by_cases h : x ∈ P
  · have low : area P T x < c := lt_of_not_ge (fun e => hx ⟨h,e⟩)
    have small : volume (sectionAt P W x + T) < ENNReal.ofReal c := by
      have j := ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt measureReal_nonneg low) |>.mpr low
      rwa [area,measureReal_def,ENNReal.ofReal_toReal
        ((section_compact k W x).add kt).measure_lt_top.ne] at j
    obtain ⟨U,sub,op,lt⟩ := Set.exists_isOpen_lt_of_lt _ _ small
    let C : Set W := W.subtype ⁻¹' (P-P)
    have kc : IsCompact C :=
      W.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage
        (by rw [sub_eq_add_neg]; exact k.add k.neg)
    let B : Set (E × W × W) := (P ×ˢ C ×ˢ T) ∩
      {q | q.1 + (q.2.1:E) ∈ P} ∩ {q | q.2.1 + q.2.2 ∈ Uᶜ}
    have kb : IsCompact B :=
      ((k.prod (kc.prod kt)).inter_right (k.isClosed.preimage
        (continuous_fst.add (W.subtypeL.continuous.comp (continuous_fst.comp continuous_snd))))).inter_right
        (op.isClosed_compl.preimage (by fun_prop))
    have no : x ∉ Prod.fst '' B := by
      rintro ⟨⟨a,u,w⟩,⟨⟨⟨_,_,hw⟩,hu⟩,bad⟩,rfl⟩
      exact bad (sub ⟨u,hu,w,hw,rfl⟩)
    filter_upwards [(kb.image continuous_fst).isClosed.isOpen_compl.mem_nhds no] with y hy
    rintro ⟨yp,le⟩
    have incl : sectionAt P W y + T ⊆ U := by
      rintro _ ⟨u,hu,w,hw,rfl⟩
      by_contra out
      have cu : u ∈ C := ⟨y+u,hu,y,yp,add_sub_cancel_left y (u:E)⟩
      exact hy ⟨(y,u,w),⟨⟨⟨yp,cu,hw⟩,hu⟩,out⟩,rfl⟩
    have b := lt_of_le_of_lt (measure_mono incl) lt
    exact (not_lt_of_ge le) (ENNReal.toReal_lt_of_lt_ofReal b)
  · filter_upwards [k.isClosed.isOpen_compl.mem_nhds h] with y hy
    exact fun m => hy m.1

theorem area_eq_of_sub_mem {a x : E} (h : x-a ∈ W) :
    area P T x = area P T a := by
  let u : W := ⟨x-a,h⟩
  have e : sectionAt P W a = {u} + sectionAt P W x := by
    ext z
    constructor
    · intro hz
      refine ⟨u,rfl,z-u,?_,add_sub_cancel _ _⟩
      change x+((z:E)-(x-a)) ∈ P
      rwa [show x+((z:E)-(x-a)) = a+z by abel]
    · rintro ⟨w,hw,q,hq,rfl⟩
      rw [mem_singleton_iff.mp hw]
      change a + (x-a+(q:E)) ∈ P
      rwa [show a + (x-a+(q:E)) = x+q by abel]
  rw [area,area,e,add_assoc,measureReal_def,measureReal_def]
  have shift : {u} + (sectionAt P W x + T) = u +ᵥ (sectionAt P W x + T) := by
    rw [singleton_add]
    rfl
  rw [shift,measure_vadd]

theorem convex_superlevel (k : IsCompact P) (v : Convex ℝ P) (d : finrank ℝ W = 2)
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty) (s : ℝ) :
    Convex ℝ {x | x ∈ P ∧ s ≤ area P T x} := by
  have pos (x : E) : 0 ≤ area P T x := measureReal_nonneg
  simpa only [Real.sqrt_le_sqrt_iff (pos _)] using
    (root_concave k v d kt vt nt).convex_ge (Real.sqrt s)

omit [FiniteDimensional ℝ X] in
/-- An almost-everywhere lower bound on the boundary propagates to the
entire base. The boundary measure may be any measure of full support
there. The section area is invariant under changes of fibre origin. -/
theorem lower_of_boundary [Nontrivial X] [MeasurableSpace X] [BorelSpace X] {p : E →ₗ[ℝ] X} {μ : Measure X}
    (k : IsCompact P) (v : Convex ℝ P) (ker : directions P ⊓ LinearMap.ker p ≤ W)
    (d : finrank ℝ W = 2) (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    {c : ℝ} (support : frontier (p '' P) ⊆ μ.support)
    (bound : ∀ᵐ y ∂μ, ∃ x ∈ P, p x = y ∧ c ≤ area P T x) :
    ∀ x ∈ P, c ≤ area P T x := by
  let A := {x | x ∈ P ∧ c ≤ area P T x}
  have cv : Convex ℝ A := convex_superlevel k v d kt vt nt c
  have cl : IsClosed (p '' A) :=
    ((compact_superlevel k kt c).image p.continuous_of_finiteDimensional).isClosed
  have front : frontier (p '' P) ⊆ p '' A := by
    refine support.trans (Measure.support_subset_of_isClosed cl ?_)
    filter_upwards [bound] with y hy
    obtain ⟨x,hx,e,b⟩ := hy
    exact ⟨x,⟨hx,b⟩,e⟩
  have ext : (p '' P).extremePoints ℝ ⊆ p '' A := by
    intro y hy
    exact front ⟨subset_closure hy.1,fun i =>
      Set.disjoint_left.mp (disjoint_interior_extremePoints _) i hy⟩
  have all := closure_minimal (convexHull_min ext (cv.linear_image p)) cl
  rw [closure_convexHull_extremePoints (k.image p.continuous_of_finiteDimensional)
    (v.linear_image p)] at all
  intro x hx
  obtain ⟨a,ha,e⟩ := all (mem_image_of_mem p hx)
  have diff : x-a ∈ W := ker ⟨Submodule.subset_span ⟨x,hx,a,ha.1,rfl⟩,
    LinearMap.mem_ker.mpr (by rw [map_sub,e,sub_self])⟩
  rw [area_eq_of_sub_mem diff]
  exact ha.2

end Matheron.Boundary
