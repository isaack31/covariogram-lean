import LensCut

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D S : Set Base} {r : Base → ℝ}

variable {n τ : RealTest} {M t : ℝ}

/-- Length measured in a coordinate along the line of contact. -/
def faceSpan (D : Set Base) (n τ : RealTest) : ℝ :=
  sSup (τ '' contacts D n) - sInf (τ '' contacts D n)

private theorem extrema (k : IsCompact S) (ne : S.Nonempty) (τ : RealTest) :
    ∃ a ∈ S, ∃ b ∈ S, (∀ x ∈ S, τ x ∈ Icc (τ a) (τ b)) ∧
      sInf (τ '' S) = τ a ∧ sSup (τ '' S) = τ b := by
  obtain ⟨a,ha,lo⟩ := k.exists_isMinOn ne τ.continuous.continuousOn
  obtain ⟨b,hb,hi⟩ := k.exists_isMaxOn ne τ.continuous.continuousOn
  refine ⟨a,ha,b,hb,fun _ h => ⟨lo h,hi h⟩,IsLeast.csInf_eq ?_,IsGreatest.csSup_eq ?_⟩
  · exact ⟨mem_image_of_mem τ ha,by rintro _ ⟨_,hx,rfl⟩;exact lo hx⟩
  · exact ⟨mem_image_of_mem τ hb,by rintro _ ⟨_,hx,rfl⟩;exact hi hx⟩

theorem face_extrema (k : IsCompact D) (ne : D.Nonempty) (n τ : RealTest) :
    ∃ a ∈ contacts D n, ∃ b ∈ contacts D n,
      (∀ x ∈ contacts D n, τ x ∈ Icc (τ a) (τ b)) ∧ faceSpan D n τ = τ b - τ a := by
  obtain ⟨x,hx,max⟩ := k.exists_isMaxOn ne n.continuous.continuousOn
  have e : contacts D n = D ∩ n ⁻¹' {n x} := by
    ext z
    exact ⟨fun h => ⟨h.1,le_antisymm (max h.1) (h.2 _ hx)⟩,
      fun h => ⟨h.1,fun _ hy => (max hy).trans_eq (show n z = n x from h.2).symm⟩⟩
  have c : IsCompact (contacts D n) := by
    rw [e]
    exact k.inter_preimage n.continuous.continuousOn isClosed_singleton
  obtain ⟨a,ha,b,hb,i,l,u⟩ := extrema c ⟨x,hx,fun _ hy => max hy⟩ τ
  exact ⟨a,ha,b,hb,i,by rw [faceSpan,l,u]⟩

/-- Interpolation between a longer upper chord and a shorter lower
one produces a chord longer than the lower one at every higher cut. -/
private theorem wide_cut (cv : Convex ℝ D) (n τ : RealTest) {x y u v : Base}
    (hx : x ∈ contacts D n) (hy : y ∈ contacts D n)
    (hu : u ∈ contacts D (-n)) (hv : v ∈ contacts D (-n))
    (low : n u < t) (high : t ≤ n x) (wide : τ v - τ u < τ y - τ x)
    {a b : Base} (ends : ∀ z ∈ D ∩ n ⁻¹' {t}, τ z ∈ Icc (τ a) (τ b)) :
    τ a + (τ v - τ u) < τ b := by
  let s := (t-n u)/(n x-n u)
  have dn := sub_pos.mpr (low.trans_le high)
  have pos : 0 < s := div_pos (sub_pos.mpr low) dn
  have le : s ≤ 1 := (div_le_one dn).mpr (sub_le_sub high le_rfl)
  have id : s * (n x - n u) = t - n u := div_mul_cancel₀ _ dn.ne'
  have mix {p q : Base} (hp : p ∈ contacts D n) (hq : q ∈ contacts D (-n)) :
      s • p + (1-s) • q ∈ D ∩ n ⁻¹' {t} := by
    refine ⟨cv hp.1 hq.1 pos.le (sub_nonneg.mpr le) (by ring),?_⟩
    change n _ = t
    have ep := le_antisymm (hx.2 p hp.1) (hp.2 x hx.1)
    have eq : n q = n u := by
      have e := le_antisymm (hu.2 q hq.1) (hq.2 u hu.1)
      simpa using e
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,ep,eq]
    linarith only [id]
  have l := (ends _ (mix hx hu)).1
  have g := (ends _ (mix hy hv)).2
  simp only [map_add,map_smul,smul_eq_mul] at l g
  linarith only [l,g,mul_lt_mul_of_pos_left wide pos]

private theorem span_le (sym : deviation D r M - D = D - deviation D r M)
    (k : IsCompact D) (cv : Convex ℝ D) (c : ContinuousOn r D)
    (nz : ∃ z ∈ D, r z ≠ M) (plateau : Convex ℝ {y ∈ D | r y = M})
    (axes : ∀ u v, n u = n v → τ u = τ v → u = v)
    (top : ∀ z ∈ contacts D n, r z = M) (bottom : ∀ z ∈ contacts D (-n), r z = M) :
    faceSpan D n τ ≤ faceSpan D (-n) τ := by
  have neD : D.Nonempty := by obtain ⟨z,hz,_⟩ := nz;exact ⟨z,hz⟩
  obtain ⟨x,hx,y,hy,_,up⟩ := face_extrema k neD n τ
  obtain ⟨u,hu,v,hv,strip,dn⟩ := face_extrema k neD (-n) τ
  rw [up,dn]
  by_contra! wide
  obtain ⟨z,hz,ne⟩ := nz
  have sc := k.of_isClosed_subset isClosed_closure (deviation_subset (r := r) (M := M) k)
  obtain ⟨p,hp,max⟩ := sc.exists_isMaxOn ⟨z,subset_closure ⟨hz,ne⟩⟩ n.continuous.continuousOn
  have stop : ∀ w ∈ deviation D r M, n w ≤ n p := fun _ h => max h
  have low : n u < n p := by
    have gt : n u < n z := by
      by_contra! e
      exact ne (bottom z ⟨hz,fun t ht => (hu.2 t ht).trans (by simpa using e)⟩)
    exact gt.trans_le (stop z (subset_closure ⟨hz,ne⟩))
  have mem := deviation_subset k hp
  have j := k.inter_preimage n.continuous.continuousOn
    (show IsClosed ({n p} : Set ℝ) from isClosed_singleton)
  obtain ⟨a,⟨ha,ea⟩,b,⟨hb,eb⟩,ends,_,_⟩ := extrema j ⟨p,mem,rfl⟩ τ
  have gap := wide_cut cv n τ hx hy hu hv low (hx.2 _ mem) wide ends
  have ra := level_at_cut cv c top stop ha ea
  have rb := level_at_cut cv c top stop hb eb
  have pair (w) (hw : w ∈ contacts (deviation D r M) n) : τ w = τ a ∨ τ w = τ b := by
    have e := le_antisymm (stop w hw.1) (hw.2 p hp)
    obtain ⟨l,g⟩ := ends w ⟨deviation_subset k hw.1,e⟩
    rcases l.eq_or_lt with f|f
    · exact Or.inl f.symm
    rcases g.eq_or_lt with i|i
    · exact Or.inr i
    exact (no_inner_contact axes plateau stop ha ea ra hb eb rb hu.1 low (bottom _ hu)
      hw.1 e f i).elim
  exact wide.not_ge (edge_bound sym sc ⟨p,hp⟩ cv n τ _ _ (τ u) _ gap pair
    (fun w hw => by simpa using strip w hw) hx hy)

/-- Opposite faces inside one convex level set have equal length.
This includes an exposed point opposite an edge, and uses no derivatives. -/
theorem spans_of_deviation_sub (sym : deviation D r M - D = D - deviation D r M)
    (k : IsCompact D) (cv : Convex ℝ D) (c : ContinuousOn r D)
    (nz : ∃ z ∈ D, r z ≠ M) (plateau : Convex ℝ {y ∈ D | r y = M})
    (axes : ∀ u v, n u = n v → τ u = τ v → u = v)
    (top : ∀ z ∈ contacts D n, r z = M) (bottom : ∀ z ∈ contacts D (-n), r z = M) :
    faceSpan D n τ = faceSpan D (-n) τ := by
  refine le_antisymm (span_le sym k cv c nz plateau axes top bottom) ?_
  have rev : ∀ u v, (-n) u = (-n) v → τ u = τ v → u = v :=
    fun u v e => axes u v (by simpa using e)
  simpa only [neg_neg] using span_le sym k cv c nz plateau rev bottom (by simpa using top)

theorem RealParity.equal_face_spans (h : RealParity D r) (k : IsCompact D) (cv : Convex ℝ D)
    (full : (interior D).Nonempty) (c : ContinuousOn r D)
    (nz : ∃ z ∈ D, r z ≠ M) (plateau : Convex ℝ {y ∈ D | r y = M})
    (axes : ∀ u v, n u = n v → τ u = τ v → u = v)
    (top : ∀ z ∈ contacts D n, r z = M) (bottom : ∀ z ∈ contacts D (-n), r z = M) :
    faceSpan D n τ = faceSpan D (-n) τ :=
  spans_of_deviation_sub ((h.twoEven k full c).deviation_sub k cv full c M)
    k cv c nz plateau axes top bottom

/-- At the maximum of a nonconstant concave profile the first ratio
alone forces the two parallel faces to have equal length. -/
theorem FirstRatio.maximum_faces (h : FirstRatio D r) (k : IsCompact D) (b : ConcaveOn ℝ D r)
    (full : (interior D).Nonempty) (c : ContinuousOn r D)
    (nz : ∃ z ∈ D, r z ≠ M) (upper : ∀ z ∈ D, r z ≤ M)
    (axes : ∀ u v, n u = n v → τ u = τ v → u = v)
    (top : ∀ z ∈ contacts D n, r z = M) (bottom : ∀ z ∈ contacts D (-n), r z = M) :
    faceSpan D n τ = faceSpan D (-n) τ := by
  have p := momentEven_of_ratio (j := 1) h k full c
  refine spans_of_deviation_sub (p.maximum_sub k b.1 full c upper)
    k b.1 c nz ?_ axes top bottom
  intro x hx y hy a d ha hd eq
  have mem := b.1 hx.1 hy.1 ha hd eq
  have le := b.2 hx.1 hy.1 ha hd eq
  rw [hx.2,hy.2,← add_smul,eq,one_smul] at le
  exact ⟨mem,le_antisymm (upper _ mem) le⟩

end Matheron.Fibre.Modes.Horizontal
