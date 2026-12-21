import PointVariation

/-! It suffices to prove a gain for increments containing the
origin. Subtract a translate of the core before estimating the
effect of a shift, so that only the excess area pays for it. -/
open Set MeasureTheory Filter Module Matheron.Liu
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {C : Set Y} {g : Y → ℝ}

private theorem gain_shift {A : Set Y} (ka : IsCompact A) (kc : IsCompact C)
    (sub : C ⊆ A) (cg : Continuous g) (zero : ∀ s, (∫ x in C, g (x+s)) = 0)
    {c : ℝ} (low : c * (volume.real A - volume.real C) ≤ ∫ x in A, g x)
    {s : Y} (close : ∀ x, g x ≤ g (x+s) + c/2) :
    c/2 * (volume.real A - volume.real C) ≤ ∫ x in A, g (x+s) := by
  have ig := cg.continuousOn.integrableOn_compact (μ := volume) ka
  have is : IntegrableOn (fun x => g (x+s)) A :=
    (cg.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact ka
  have ic : IntegrableOn (fun _ : Y => c/2) (A \ C) :=
    integrableOn_const (measure_lt_top_mono sdiff_subset ka.measure_lt_top).ne
  have e := setIntegral_mono_on (ig.mono_set sdiff_subset) ((is.mono_set sdiff_subset).add ic)
    (ka.measurableSet.diff kc.measurableSet) (fun x _ => close x)
  have z : (∫ x in C, g x) = 0 := by simpa using zero 0
  simp only [Pi.add_apply] at e
  rw [integral_add (is.mono_set sdiff_subset) ic,setIntegral_sdiff kc.measurableSet ig sub,
    setIntegral_sdiff kc.measurableSet is sub,zero,z,setIntegral_const,smul_eq_mul,
    measureReal_sdiff sub kc.measurableSet ka.measure_lt_top.ne] at e
  linarith only [e,low]

/-- Pick the origin of each increment before estimating the translation.
For instance it can bisect a prescribed projection. -/
theorem VariationGain.of_recenter {P : Set Y → Prop}
    (pick : ∀ U : Set Y, IsCompact U → Convex ℝ U → U.Nonempty → ∃ b ∈ U, P ((-b) +ᵥ U))
    (kc : IsCompact C) (cg : UniformContinuous g)
    (zero : ∀ s, (∫ x in C, g (x+s)) = 0)
    {c ε : ℝ} (pc : 0 < c) (pe : 0 < ε)
    (bound : ∀ V : Set Y, IsCompact V → Convex ℝ V → 0 ∈ V → P V → (∀ v ∈ V, ‖v‖ < ε) →
      c * (volume.real (V+C) - volume.real C) ≤ ∫ x in V+C, g x) : VariationGain C g := by
  obtain ⟨δ,pδ,step⟩ := Metric.uniformContinuous_iff.mp cg _ (half_pos pc)
  refine ⟨c/2,half_pos pc,min δ (ε/2),lt_min pδ (half_pos pe),?_⟩
  intro U ku vu nu s small
  obtain ⟨b,hb,ok⟩ := pick U ku vu nu
  let V := (-b) +ᵥ U
  have kv : IsCompact V := ku.vadd _
  have vv : Convex ℝ V := vu.translate _
  have nv : (0:Y) ∈ V := ⟨b,hb,neg_add_cancel _⟩
  have tiny (v) (hv : v ∈ V) : ‖v‖ < ε := by
    obtain ⟨y,hy,rfl⟩ := hv
    have e : -b +ᵥ y = (s+y) - (s+b) := by rw [vadd_eq_add]; abel
    change ‖-b +ᵥ y‖ < ε
    rw [e]
    exact (norm_sub_le _ _).trans_lt (by linarith only [(lt_min_iff.mp (small b hb)).2,
      (lt_min_iff.mp (small y hy)).2])
  have close (x : Y) : g x ≤ g (x+(s+b)) + c/2 := by
    have d : dist x (x+(s+b)) < δ := by
      rw [dist_eq_norm,← sub_sub,sub_self,zero_sub,norm_neg]
      exact (lt_min_iff.mp (small b hb)).1
    have m := step d
    rw [Real.dist_eq] at m
    linarith only [(abs_lt.mp m).2]
  have sub : C ⊆ V+C := fun x hx => ⟨0,nv,x,hx,zero_add _⟩
  have low := gain_shift (kv.add kc) kc sub cg.continuous zero (bound V kv vv nv ok tiny) close
  have shape : U+C = b +ᵥ (V+C) := by
    ext x
    rw [mem_vadd_set_iff_neg_vadd_mem]
    constructor
    · rintro ⟨y,hy,z,hz,rfl⟩
      exact ⟨_,vadd_mem_vadd_set hy,z,hz,add_assoc _ _ _⟩
    rintro ⟨_,⟨y,hy,rfl⟩,z,hz,h⟩
    refine ⟨y,hy,z,hz,add_left_cancel (a := -b) ?_⟩
    exact (add_assoc _ _ _).symm.trans h
  have vol : volume.real (U+C) = volume.real (V+C) := by
    rw [shape,measureReal_def,measure_vadd]
    rfl
  rw [vol]
  refine low.trans_eq ?_
  rw [← integral_indicator (ku.add kc).measurableSet,← integral_add_left_eq_self (μ := volume) _ b,
    ← integral_indicator (kv.add kc).measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  have m : b+x ∈ U+C ↔ x ∈ V+C := by rw [shape,mem_vadd_set_iff_neg_vadd_mem,vadd_eq_add,neg_add_cancel_left]
  by_cases hx : x ∈ V+C
  · rw [indicator_of_mem (m.mpr hx),indicator_of_mem hx]
    rw [add_comm b x,add_assoc,add_comm b s]
  · rw [indicator_of_notMem (mt m.mp hx),indicator_of_notMem hx]

theorem VariationGain.of_centred (kc : IsCompact C) (cg : UniformContinuous g)
    (zero : ∀ s, (∫ x in C, g (x+s)) = 0)
    {c ε : ℝ} (pc : 0 < c) (pe : 0 < ε)
    (bound : ∀ V : Set Y, IsCompact V → Convex ℝ V → 0 ∈ V → (∀ v ∈ V, ‖v‖ < ε) →
      c * (volume.real (V+C) - volume.real C) ≤ ∫ x in V+C, g x) : VariationGain C g := by
  exact of_recenter (P := fun _ => True) (fun _ _ _ n => n.imp fun _ h => ⟨h,trivial⟩)
    kc cg zero pc pe (fun V k v o _ => bound V k v o)

end Matheron.Boundary
