import SixthTail
import BoundaryArea

/-! The density in the middle estimate may be the section volume of a
compact convex lift. The sections are six-dimensional, as for the
hypograph of a nonnegative concave weight on a five-dimensional slice. -/
open Set MeasureTheory Real Module
open scoped Pointwise
noncomputable section
namespace Matheron.Contact.Tangential
abbrev Five := EuclideanSpace ℝ (Fin 5)
abbrev SliceSpace := WithLp 2 (Five × ℝ)
abbrev view := WithLp.prodContinuousLinearEquiv 2 ℝ Five ℝ

def level (K : Set (ℝ × SliceSpace)) (x : ℝ) : Set SliceSpace := {z | (x,z) ∈ K}
def density (K : Set (ℝ × SliceSpace)) (x : ℝ) : ℝ := volume.real (level K x)

variable {K : Set (ℝ × SliceSpace)} {W : ℝ}

theorem compact_level (k : IsCompact K) (x : ℝ) : IsCompact (level K x) :=
  (k.image continuous_snd).of_isClosed_subset
    (k.isClosed.preimage (continuous_const.prodMk continuous_id)) fun w hw => ⟨(x,w),hw,rfl⟩

theorem density_integrable (k : IsCompact K) : Integrable (density K) := by
  have int : Integrable (K.indicator (1 : ℝ × SliceSpace → ℝ))
      ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff k.measurableSet).mpr (integrableOn_const k.measure_lt_top.ne)
  refine int.integral_prod_left.congr (Filter.Eventually.of_forall fun x => ?_)
  rw [density,← integral_indicator_one (compact_level k x).measurableSet]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hx : (x,z) ∈ K <;> simp [level,hx]

def volumeRoot (K : Set (ℝ × SliceSpace)) (x : ℝ) := density K x ^ ((6:ℝ)⁻¹)

theorem volumeRoot_power (K : Set (ℝ × SliceSpace)) (x : ℝ) : volumeRoot K x ^ 6 = density K x := by
  simpa only [volumeRoot,Nat.cast_ofNat] using
    (rpow_inv_natCast_pow (x := density K x) measureReal_nonneg (by decide : (6:ℕ) ≠ 0))

theorem lifted_root (k : IsCompact K) (v : Convex ℝ K)
    (n : ∀ x ∈ Icc 0 W, (level K x).Nonempty) : SixthRoot (volumeRoot K) W := by
  refine ⟨⟨convex_Icc 0 W,?_⟩,fun x _ => rpow_nonneg measureReal_nonneg _⟩
  intro x hx y hy a b ha hb e
  have sub : a • level K x + b • level K y ⊆ level K (a • x + b • y) := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩
    exact v (show (x,p) ∈ K from hp) (show (y,q) ∈ K from hq) ha hb e
  have fin := (compact_level k (a • x + b • y)).measure_lt_top (μ := volume)
  have dim : finrank ℝ SliceSpace = 6 := by
    rw [view.toLinearEquiv.finrank_eq,finrank_prod]
    simp [Five]
  have bm := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le
    (show finrank ℝ SliceSpace ≠ 0 by rw [dim]; decide)
    (n x hx) (n y hy) (compact_level k y).measurableSet.nullMeasurableSet
    ha hb (ne_top_of_le_ne_top fin.ne (measure_mono sub))
  simp only [dim,Nat.cast_ofNat] at bm
  exact bm.trans (rpow_le_rpow measureReal_nonneg (measureReal_mono sub fin.ne) (by positivity))

theorem lifted_middle (k : IsCompact K) (v : Convex ℝ K)
    (n : ∀ x ∈ Icc 0 W, (level K x).Nonempty)
    {C R q : ℝ} (hc : 0 ≤ C) (hR : π ≤ R) (wide : 2*R+2*π ≤ W) (hq : q < 1)
    (env : ∀ x, R ≤ depth W x → density K x ≤ C*(depth W x)^q) :
    ‖middle (density K) R (W-R)‖ ≤ edgeCost q * C * R^(q-1) := by
  have e : (fun x => volumeRoot K x ^ 6) = density K := funext (volumeRoot_power K)
  simpa only [e] using (lifted_root k v n).middle_estimate
    (by rw [e]; exact density_integrable k) hc hR wide hq
    (by simpa only [volumeRoot_power] using env)

end Matheron.Contact.Tangential
