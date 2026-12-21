import ColumnTilt
import CanonicalFive

/-! Disintegrate a five-dimensional slice into one tangential
coordinate and four fibre coordinates. The origins of the four
coordinates can depend on the point of the chord. -/
open Set MeasureTheory Filter Matheron.Boundary
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)

open Tangential

variable {J : Set (X₂ × X₄)} {S : Set Five} {l : ℝ}

/-- Translations in each fibre cancel before the outer integration. -/
theorem slice5_disintegrate (k : IsCompact J) (ks : IsCompact S)
    (y : ℝ → X₂) (τ : ℝ) (δ : ℝ → X₄) (pl : 0 < l)
    (eq : ∀ t v, packFive (t,v) ∈ S ↔ (y (τ+l*t),v+δ t) ∈ J) :
    volume.real S = (∫ s, fibreVolume J (y s)) / l := by
  let D := packFive ⁻¹' S
  have ms : MeasurableSet D := ks.measurableSet.preimage packFive_preserving.measurable
  have vol : volume D = volume S :=
    packFive_preserving.measure_preimage ks.measurableSet.nullMeasurableSet
  have int : Integrable (D.indicator (1 : ℝ × X₄ → ℝ)) ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff ms).mpr (integrableOn_const (vol.trans_ne ks.measure_lt_top.ne))
  have fibre (t : ℝ) : ∫ v : X₄, D.indicator (1 : ℝ × X₄ → ℝ) (t,v) =
      fibreVolume J (y (τ+l*t)) := by
    let B := sec4 J (y (τ+l*t))
    have same (v : X₄) : D.indicator (1 : ℝ × X₄ → ℝ) (t,v) =
        B.indicator (1 : X₄ → ℝ) (v+δ t) := by
      have e : (t,v) ∈ D ↔ v+δ t ∈ B := eq t v
      by_cases h : (t,v) ∈ D
      · rw [indicator_of_mem h,indicator_of_mem (e.mp h)]
        rfl
      rw [indicator_of_notMem h,indicator_of_notMem (mt e.mpr h)]
    simp_rw [same]
    rw [integral_add_right_eq_self,integral_indicator_one (sec4_compact k _).measurableSet]
    rfl
  rw [show volume.real S = volume.real D by rw [measureReal_def,measureReal_def,vol],
    ← integral_indicator_one ms,Measure.volume_eq_prod,integral_prod _ int]
  simp_rw [fibre]
  let g (t : ℝ) := fibreVolume J (y t)
  change (∫ t : ℝ, g (τ+l • t)) = (∫ s, g s) / l
  rw [Measure.integral_comp_smul_of_nonneg volume (fun z : ℝ => g (τ+z)) l (hR := pl.le),
    integral_add_left_eq_self,Module.finrank_self,pow_one,smul_eq_mul,div_eq_inv_mul]

/-- A set identity in the chart gives exactly the normalized column,
including at depths where the chord degenerates or is empty. -/
theorem ChordFrame.slice_volume {n : X₂} (A : ChordFrame n) {D : Set X₂}
    (k : IsCompact J) (proj : Prod.fst '' J = D) (ks : IsCompact S)
    (r τ : ℝ) (δ : ℝ → X₄) (pl : 0 < l)
    (eq : ∀ t v, packFive (t,v) ∈ S ↔ (A.point D r (τ+l*t),v+δ t) ∈ J) :
    volume.real S = A.column D (fibreVolume J) r / l := by
  have off (t) (ht : t ∉ A.strip D r) : fibreVolume J (A.point D r t) = 0 := by
    have empty : sec4 J (A.point D r t) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      apply ht
      change A.point D r t ∈ D
      exact proj.le ⟨(A.point D r t,v),hv,rfl⟩
    rw [fibreVolume,empty,measureReal_empty]
  rw [slice5_disintegrate k ks (A.point D r) τ δ pl eq,column,
    setIntegral_eq_integral_of_forall_compl_eq_zero off]

end Matheron.Contact
