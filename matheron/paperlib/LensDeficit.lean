import LensBasic

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D S : Set Base} {r : Base → ℝ}

variable {M : ℝ}

/-- The closed support of the deviation from any given value on D.
Taking M to be the maximum detects the part outside a flat top. -/
def deviation (D : Set Base) (r : Base → ℝ) (M : ℝ) :=
  closure {x ∈ D | r x ≠ M}

theorem deviation_subset (k : IsCompact D) : deviation D r M ⊆ D :=
  closure_minimal (fun _ hx => hx.1) k.isClosed

private theorem interior_deviation (b : Convex ℝ D) (full : (interior D).Nonempty)
    (c : ContinuousOn r D) :
    deviation D r M ⊆ closure {x ∈ interior D | r x ≠ M} := by
  apply closure_minimal _ isClosed_closure
  rintro x ⟨hx,ne⟩
  have : (𝓝[interior D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [b.closure_interior_eq_closure_of_nonempty_interior full]
    exact subset_closure hx)
  apply mem_closure_iff_nhds.mpr
  intro t ht
  exact ((eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds ht)).and
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      (((c x hx).mono interior_subset).tendsto.eventually_ne ne))).exists

private theorem shift_deviation (k : IsCompact D) (b : Convex ℝ D)
    (c : ContinuousOn r D) (φ : ℝ → ℝ) (cp : Continuous φ)
    (pos : ∀ x ∈ D, 0 ≤ φ (r x)) (root : ∀ s, φ s = 0 ↔ s = M)
    (mass : ∀ v, (∫ x in lens D v, φ (r (x-v))) = ∫ x in lens D v, φ (r x))
    {x y : Base} (hx : x ∈ interior D) (hy : y ∈ interior D)
    (ne : r x ≠ M) : x-y ∈ D - deviation D r M := by
  let v := x-y
  have i : x ∈ interior (lens D v) := lens_full hx (by simpa [v] using hy)
  by_contra no
  have e (z) (hz : z ∈ lens D v) : r (z-v) = M := by
    by_contra n
    exact no ⟨z,hz.1,z-v,subset_closure ⟨hz.2,n⟩,sub_sub_cancel z v⟩
  have zero : ∫ z in lens D v, φ (r z) = 0 := by
    rw [← mass v]
    exact setIntegral_eq_zero_of_forall_eq_zero (fun z hz => (root _).mpr (e z hz))
  have cont : ContinuousOn (fun z => φ (r z)) (lens D v) :=
    cp.comp_continuousOn (c.mono inter_subset_left)
  have g : φ (r x) = 0 := eq_of_nonneg_integral (lens_compact k v) (lens_convex b v)
    ⟨_,i⟩ cont (fun z hz => pos z hz.1) zero (interior_subset i)
  exact ne ((root _).mp g)

private theorem deviation_sub_of_weight (k : IsCompact D) (b : Convex ℝ D)
    (full : (interior D).Nonempty) (c : ContinuousOn r D) (φ : ℝ → ℝ) (cp : Continuous φ)
    (pos : ∀ x ∈ D, 0 ≤ φ (r x)) (root : ∀ s, φ s = 0 ↔ s = M)
    (mass : ∀ v, (∫ x in lens D v, φ (r (x-v))) = ∫ x in lens D v, φ (r x)) :
    deviation D r M - D = D - deviation D r M := by
  have sc := k.of_isClosed_subset isClosed_closure (deviation_subset (r := r) (M := M) k)
  have closed : IsClosed (D - deviation D r M) := by
    rw [sub_eq_add_neg]
    exact (k.add sc.neg).isClosed
  let δ (p : Base × Base) := p.1-p.2
  have sub : {x ∈ interior D | r x ≠ M} ×ˢ interior D ⊆ δ ⁻¹' (D - deviation D r M) :=
    fun _ hp => shift_deviation k b c φ cp pos root mass hp.1.1 hp.2 hp.1.2
  have inc := closure_minimal sub (closed.preimage (continuous_fst.sub continuous_snd))
  rw [closure_prod_eq,b.closure_interior_eq_closure_of_nonempty_interior full] at inc
  have f : deviation D r M - D ⊆ D - deviation D r M := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact inc (a := (x,y)) ⟨interior_deviation b full c hx,subset_closure hy⟩
  refine Subset.antisymm f ?_
  rintro _ ⟨y,hy,x,hx,rfl⟩
  obtain ⟨a,ha,t,ht,e⟩ := f (sub_mem_sub hx hy)
  exact ⟨t,ht,a,ha,by change a-t = x-y at e;change t-a = y-x;rw [← neg_sub a t,e,neg_sub]⟩

/-- The two moments detect the deviation from any given value. -/
theorem TwoEven.deviation_sub (h : TwoEven D r) (k : IsCompact D) (b : Convex ℝ D)
    (full : (interior D).Nonempty) (c : ContinuousOn r D) (M : ℝ) :
    deviation D r M - D = D - deviation D r M :=
  deviation_sub_of_weight k b full c (fun s => (M-s)^2) (by fun_prop)
    (fun _ _ => sq_nonneg _) (fun s => by simp [sub_eq_zero,eq_comm]) (h.squared k b c M)

/-- At the maximum a linear nonnegative weight suffices. -/
theorem MomentEven.maximum_sub (h : MomentEven D r 1) (k : IsCompact D) (b : Convex ℝ D)
    (full : (interior D).Nonempty) (c : ContinuousOn r D) (upper : ∀ x ∈ D, r x ≤ M) :
    deviation D r M - D = D - deviation D r M := by
  refine deviation_sub_of_weight k b full c (fun s => M-s) (by fun_prop)
    (fun x hx => sub_nonneg.mpr (upper x hx)) (fun s => by simp [sub_eq_zero,eq_comm]) ?_
  intro v
  have t := lens_compact k v
  have i : IntegrableOn (fun _ => M) (lens D v) := integrableOn_const t.measure_lt_top.ne
  rw [integral_sub i ((on_sub c).integrableOn_compact t),
    integral_sub i ((c.mono inter_subset_left).integrableOn_compact t)]
  exact congrArg (fun z => (∫ _x in lens D v, M) - z)
    (by simpa only [lens,pow_one] using (h.intersection k b c v).symm)

end Matheron.Fibre.Modes.Horizontal
