import CapContraction
import Mathlib.Analysis.Convex.Integral

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

namespace Caps

open scoped Pointwise

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem depth_affine (hK : Body K) (u x y : E) (a b : ℝ) (e : a + b = 1) :
    depth hK u (a • x + b • y) = a * depth hK u x + b * depth hK u y := by
  simp only [depth,inner_add_right,real_inner_smul_right]
  linear_combination -(hK.support 0 u) * e

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cap_body (hK : Body K) (u : E) {t : ℝ} (ht : 0 < t) :
    Body (cap hK u t) := by
  have ct : Continuous (depth hK u) := continuous_const.sub (innerSL ℝ u).continuous
  refine ⟨?_,compact hK u t,?_⟩
  · intro x hx y hy a b ha hb e
    refine ⟨hK.convex hx.1 hy.1 ha hb e,?_⟩
    change depth hK u _ ≤ t
    rw [depth_affine hK u x y a b e]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans_eq (by rw [← add_mul,e,one_mul])
  · obtain ⟨p,hp,e,_⟩ := hK.max_support 0 u
    rw [sub_zero] at e
    have cp : p ∈ closure (interior K) := by
      rw [hK.convex.closure_interior_eq_closure_of_nonempty_interior hK.full,
        hK.compact.isClosed.closure_eq]
      exact hp
    have o : IsOpen {x | depth hK u x < t} := isOpen_lt ct continuous_const
    have l : depth hK u p < t := by
      unfold depth; rw [show hK.support 0 u = ⟪u,p⟫ from e,sub_self];exact ht
    obtain ⟨x,hx,hy⟩ := mem_closure_iff.mp cp _ o l
    exact ⟨x,interior_maximal (show {x | depth hK u x < t} ∩ interior K ⊆ cap hK u t from
      fun z h => ⟨interior_subset h.2,(show depth hK u z < t from h.1).le⟩) (o.inter isOpen_interior) ⟨hx,hy⟩⟩

def shrink (p : E) (a : ℝ) (S : Set E) := ((1-a) • p) +ᵥ (a • S)

theorem shrink_vol (p : E) {a : ℝ} (ha : 0 ≤ a) (S : Set E) :
    volume.real (shrink p a S) = a ^ Module.finrank ℝ E * volume.real S := by
  rw [shrink,measureReal_def,measure_vadd,Measure.addHaar_smul,ENNReal.toReal_mul,
    abs_of_nonneg (pow_nonneg ha _), ENNReal.toReal_ofReal (pow_nonneg ha _)]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem shrink_compact {S : Set E} (s : IsCompact S) (p : E) (a : ℝ) :
    IsCompact (shrink p a S) := (s.smul a).vadd _

theorem growth (hK : Body K) (u : E) (t : ℝ) {a : ℝ} (ha : 1 ≤ a) :
    volume.real (cap hK u (a*t)) ≤ a ^ Module.finrank ℝ E * volume.real (cap hK u t) := by
  have pos : 0 < a := by linarith
  obtain ⟨p,hp,e,_⟩ := hK.max_support 0 u
  rw [sub_zero] at e
  have sub : shrink p a⁻¹ (cap hK u (a*t)) ⊆ cap hK u t := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have h : 0 ≤ 1 - a⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ha)
    have d : 1 - a⁻¹ + a⁻¹ = 1 := sub_add_cancel _ _
    refine ⟨hK.convex hp hx.1 h (inv_pos.mpr pos).le d,?_⟩
    change depth hK u ((1 - a⁻¹) • p + a⁻¹ • x) ≤ t
    have z : depth hK u p = 0 := sub_eq_zero.mpr e
    rw [depth_affine _ _ _ _ _ _ d,z,mul_zero,zero_add,inv_mul_le_iff₀ pos]
    exact hx.2
  have b := measureReal_mono (μ := volume) sub (compact hK u t).measure_lt_top.ne
  rwa [shrink_vol p (inv_pos.mpr pos).le,inv_pow,inv_mul_le_iff₀ (pow_pos pos _)] at b

end Caps

end Matheron
