import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A convex depth function can put mass on the minimum face. Away
from that face the depth distribution is locally dominated by length.
Only homotheties of sublevel sets are needed. -/
open Set MeasureTheory Filter
open scoped ENNReal Pointwise Topology
noncomputable section
namespace Matheron.Contact.Facet

private theorem ac_of_intervals {μ : Measure ℝ} {C : ℝ} (pos : 0 < C)
    (bound : ∀ a b : ℝ, a < b → μ (Ioc a b) ≤ ENNReal.ofReal (C * (b-a))) :
    μ ≪ volume := by
  let c := ENNReal.ofReal C
  have cp : c ≠ 0 := (ENNReal.ofReal_pos.mpr pos).ne'
  have cf : c ≠ ∞ := ENNReal.ofReal_ne_top
  refine (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr cf)).trans
    (Measure.absolutelyContinuous_of_le ?_)
  rw [Real.volume_eq_stieltjes_id, StieltjesFunction.measure]
  change (c⁻¹ • μ).toOuterMeasure ≤ StieltjesFunction.id.outer
  apply OuterMeasure.le_ofFunction.mpr
  intro s
  rw [StieltjesFunction.length_eq]
  refine le_iInf fun a => le_iInf fun b => le_iInf fun h => ?_
  have sub : s ⊆ Ioc a b := fun t ht => h ⟨ht,not_isBot t⟩
  change (c⁻¹ • μ) s ≤ ENNReal.ofReal (b - a)
  refine (measure_mono sub).trans ?_
  change c⁻¹ * μ (Ioc a b) ≤ ENNReal.ofReal (b - a)
  rcases lt_or_ge a b with hab | hab
  · have H := bound a b hab
    rw [ENNReal.ofReal_mul pos.le] at H
    exact (mul_le_mul_right H c⁻¹).trans_eq (by
      change c⁻¹ * (c * _) = _
      rw [← mul_assoc, ENNReal.inv_mul_cancel cp cf,one_mul])
  simp [Ioc_eq_empty_of_le hab]

private theorem ac_away {μ : Measure ℝ}
    (loc : ∀ ε : ℝ, 0 < ε → μ.restrict (Ioi ε) ≪ volume) :
    μ.restrict (Ioi 0) ≪ volume := by
  intro s hs
  rw [Measure.restrict_apply' measurableSet_Ioi]
  have z (n : ℕ) : μ (s ∩ Ioi (1 / ((n:ℝ)+1))) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Ioi]
    exact loc _ (by positivity) hs
  refine measure_mono_null ?_ (measure_iUnion_null z)
  rintro x ⟨hx,h⟩
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < x from h)
  exact mem_iUnion.mpr ⟨n,hx,hn⟩

variable {Y : Type}

def cap (D : Set Y) (d : Y → ℝ) (t : ℝ) := d ⁻¹' Iic t ∩ D

theorem depth_ac [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {D : Set Y} (k : IsCompact D) (d : Y → ℝ) (m : Measurable d)
    (shrink : ∃ p : Y, ∀ b : ℝ, 0 < b → ∀ r ∈ Icc (0:ℝ) 1,
      ((1-r) • p) +ᵥ (r • cap D d b) ⊆ cap D d (r*b)) :
    ((volume.restrict D).map d).restrict (Ioi 0) ≪ volume := by
  obtain ⟨p,hp⟩ := shrink
  let T := cap D d
  have sub (t : ℝ) : T t ⊆ D := inter_subset_right
  have meas (t : ℝ) : MeasurableSet (T t) :=
    (m measurableSet_Iic).inter k.measurableSet
  have fin (t : ℝ) : volume (T t) ≠ ∞ :=
    ((measure_mono (sub t)).trans_lt k.measure_lt_top).ne
  apply ac_away
  intro ε he
  let n := Module.finrank ℝ Y
  let C := ((n:ℝ) * volume.real D + 1) / ε
  refine ac_of_intervals (C := C) (by unfold C; positivity) ?_
  intro a b hab
  rw [Measure.restrict_apply' measurableSet_Ioi]
  let x := max a ε
  have eq : Ioc a b ∩ Ioi ε = Ioc x b := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi, x, max_lt_iff]
    exact and_assoc.trans (and_congr_right fun _ => and_comm) |>.trans and_assoc.symm
  rw [eq]
  rcases lt_or_ge x b with h | h
  · have ex : ε ≤ x := le_max_right _ _
    have xp := he.trans_le ex
    have bp := xp.trans h
    let r := x/b
    have pos : 0 ≤ r := div_nonneg xp.le bp.le
    have small : r ≤ 1 := (div_le_one bp).mpr h.le
    have scale := hp b bp r ⟨pos,small⟩
    rw [show r*b = x from div_mul_cancel₀ _ bp.ne'] at scale
    have low := measureReal_mono (μ := volume) scale (fin x)
    rw [measureReal_def, measure_vadd, Measure.addHaar_smul_of_nonneg volume pos,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg pos _)] at low
    change r^n * volume.real (T b) ≤ volume.real (T x) at low
    have pre : d ⁻¹' Ioc x b ∩ D = T b \ T x := by
      ext t
      simp only [T,cap,mem_inter_iff,mem_preimage,mem_Ioc,mem_Iic,Set.mem_sdiff]
      constructor
      · exact fun ⟨⟨u,v⟩,w⟩ => ⟨⟨v,w⟩,fun h' => (not_le.mpr u) h'.1⟩
      exact fun ⟨⟨v,w⟩,u⟩ => ⟨⟨lt_of_not_ge (fun e => u ⟨e,w⟩),v⟩,w⟩
    rw [Measure.map_apply m measurableSet_Ioc,
      Measure.restrict_apply (m measurableSet_Ioc),pre]
    have inc : T x ⊆ T b := inter_subset_inter_left D (preimage_mono (Iic_subset_Iic.mpr h.le))
    have fin' : volume (T b \ T x) ≠ ∞ := ne_top_of_le_ne_top (fin b) (measure_mono sdiff_subset)
    rw [← ENNReal.ofReal_toReal fin']
    apply ENNReal.ofReal_le_ofReal
    change volume.real (T b \ T x) ≤ _
    rw [measureReal_sdiff inc (meas x) (fin b)]
    have bern : 1-r^n ≤ (n:ℝ)*(1-r) := by
      have q := one_add_mul_le_pow (show -2 ≤ r-1 by linarith) n
      rw [show 1+(r-1) = r by ring] at q
      linarith
    have ratio : 1 - r ≤ (b-a)/ε := by
      rw [show 1-r = (b-x)/b by unfold r; field_simp]
      exact div_le_div₀ (sub_nonneg.mpr hab.le) (sub_le_sub_left (le_max_left a ε) _)
        he (ex.trans h.le)
    calc
      _ ≤ (1-r^n) * volume.real (T b) := by linarith
      _ ≤ (n:ℝ)*((b-a)/ε) * volume.real (T b) := by
        gcongr
        exact bern.trans (by gcongr)
      _ ≤ (n:ℝ)*((b-a)/ε) * volume.real D :=
        mul_le_mul_of_nonneg_left (measureReal_mono (sub b) k.measure_lt_top.ne)
          (by have := sub_pos.mpr hab; positivity)
      _ ≤ C * (b-a) := by unfold C; field_simp; linarith
  simp [Ioc_eq_empty_of_le h]

end Matheron.Contact.Facet
