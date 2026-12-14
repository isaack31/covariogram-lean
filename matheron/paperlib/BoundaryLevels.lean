import UniformSections

open Set Module Filter MeasureTheory
open scoped Pointwise Topology ENNReal
noncomputable section
namespace Matheron.Boundary
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {D : Set X}

/-- Midpoint symmetrization. For planar convex sets its area gain
is half the mixed-area deficit. -/
def mid (D : Set X) : Set X := (1-(1/2:ℝ)) • D + (1/2:ℝ) • (-D)

theorem mid_strict (h : Body D) (bad : ¬ HasCentre D) : volume D < volume (mid D) := by
  by_contra! le
  have p : volume D ≠ 0 :=
    ((isOpen_interior.measure_pos volume h.full).trans_le (measure_mono interior_subset)).ne'
  obtain ⟨z,e⟩ := h.convex.exists_eq_vadd_of_volume_le h.compact p h.convex.neg
    h.compact.neg (by rwa [Measure.measure_neg]) (show 0 < (1/2:ℝ) by norm_num)
    (by norm_num) (by
      rw [Measure.measure_neg,← ENNReal.rpow_add _ _ p h.compact.measure_lt_top.ne,
        sub_add_cancel,ENNReal.rpow_one]
      exact le)
  apply bad
  refine ⟨-z, fun x => ?_⟩
  have sym {u : X} (hu : u ∈ D) : -z-u ∈ D := by
    have a : z+u ∈ -D := by rw [e];exact ⟨u,hu,rfl⟩
    simpa [sub_eq_add_neg,add_comm] using (show -(z+u) ∈ D from a)
  exact ⟨sym,fun h => by simpa using sym h⟩

private theorem shrink (h : Body D) (bad : ¬ HasCentre D) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ volume D < volume ((1-t) • mid D) := by
  have k : IsCompact (mid D) :=
    (h.compact.image (continuous_const.smul continuous_id)).add
      (h.compact.neg.image (continuous_const.smul continuous_id))
  have g : Continuous (fun t : ℝ => |(1-t) ^ finrank ℝ X| * volume.real (mid D)) := by
    fun_prop
  have pos : volume.real D < volume.real (mid D) :=
    (ENNReal.toReal_lt_toReal h.compact.measure_lt_top.ne k.measure_lt_top.ne).mpr (mid_strict h bad)
  have near := (g.continuousAt (x := 0)).eventually
    (lt_mem_nhds (show volume.real D < |(1-(0:ℝ)) ^ finrank ℝ X| * volume.real (mid D)
      by simpa using pos))
  have pos' : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have sm : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨t,ht,lt,u⟩ := (pos'.and (sm.and (near.filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨t,ht,lt,?_⟩
  apply lt_of_not_ge
  intro le
  have j := ENNReal.toReal_mono h.compact.measure_lt_top.ne le
  rw [Measure.addHaar_smul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)] at j
  exact u.not_ge j

/-- An interval of levels containing one common contracted copy of D
already gives a strictly positive integral. No continuity of mixed areas
and no measurability of the family of sets are needed. -/
theorem gain_pos (h : Body D) (bad : ¬ HasCentre D) {J : ℝ → Set X} {c : ℝ}
    (inside : ∀ s, J s ⊆ D)
    (thick : ∀ t : ℝ, 0 < t → t < 1 → ∃ b > c, ∃ z : X, ∀ s ∈ Ioo c b,
      ∀ x ∈ D, (1-t) • x + z ∈ J s) :
    0 < ∫⁻ s in Ioi c, volume (mid (J s)) - volume (J s) := by
  obtain ⟨t,ht,lt,gap⟩ := shrink h bad
  obtain ⟨b,hb,z,inc⟩ := thick t ht lt
  have incl (s) (hs : s ∈ Ioo c b) : (1-t) • mid D ⊆ mid (J s) := by
    rintro _ ⟨_,⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨_,inc s hs x hx,rfl⟩,_,⟨-((1-t) • (-y)+z),?_,rfl⟩,?_⟩
    · rw [Set.mem_neg,neg_neg]
      exact inc s hs _ hy
    · change (1-(1/2:ℝ)) • ((1-t) • x+z) + (1/2:ℝ) • -((1-t) • (-y)+z) =
        (1-t) • ((1-(1/2:ℝ)) • x + (1/2:ℝ) • y)
      module
  let δ := volume ((1-t) • mid D) - volume D
  calc
    0 < ∫⁻ _ in Ioo c b, δ := by
      rw [setLIntegral_const,Real.volume_Ioo]
      exact ENNReal.mul_pos (tsub_pos_of_lt gap).ne' (ENNReal.ofReal_pos.mpr (sub_pos.mpr hb)).ne'
    _ ≤ ∫⁻ s in Ioo c b, volume (mid (J s)) - volume (J s) :=
      setLIntegral_mono' measurableSet_Ioo fun s hs =>
        tsub_le_tsub (measure_mono (incl s hs)) (measure_mono (inside s))
    _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self

end Matheron.Boundary
