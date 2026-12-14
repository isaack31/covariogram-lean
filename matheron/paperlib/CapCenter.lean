import CapGeometry

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

namespace Caps

def centre (S : Set E) : E := ⨍ y in S, y

theorem positive (hK : Body K) : volume K ≠ 0 :=
  ((isOpen_interior.measure_pos volume hK.full).trans_le (measure_mono interior_subset)).ne'

theorem centre_mem (hK : Body K) : centre K ∈ K :=
  hK.convex.set_average_mem hK.compact.isClosed (positive hK) hK.compact.measure_lt_top.ne
    (ae_restrict_mem hK.compact.measurableSet) (continuous_id.continuousOn.integrableOn_compact
      hK.compact)

theorem centre_depth (hK : Body K) (hL : Body L) (v : E) :
    (∫ y in L, depth hK v y) = volume.real L * depth hK v (centre L) := by
  let : IsFiniteMeasure (volume.restrict L) := isFiniteMeasure_restrict.mpr hL.compact.measure_lt_top.ne
  have pos := ENNReal.toReal_pos (positive hL) hL.compact.measure_lt_top.ne
  have p : 0 < volume.real L := pos
  have i : IntegrableOn (fun y : E => y) L volume :=
    continuous_id.continuousOn.integrableOn_compact hL.compact
  have j : IntegrableOn (fun y => ⟪v,y⟫) L volume :=
    (innerSL ℝ v).continuous.continuousOn.integrableOn_compact hL.compact
  unfold depth centre
  rw [setAverage_eq,real_inner_smul_right,integral_sub (integrable_const _) j,
    integral_inner i,setIntegral_const,smul_eq_mul]
  field_simp

/-- Average the deficit on a half-sized copy based at x. This loses a
dimension-dependent factor but requires no sharp centroid inequality. -/
theorem centre_le (hK : Body K) (hL : Body L) (sub : L ⊆ K) {x : E} (hx : x ∈ L) (v : E) :
    depth hK v x ≤ 2 * 2 ^ Module.finrank ℝ E * depth hK v (centre L) := by
  let f := fun y => max (depth hK v y) 0
  have c : Continuous f := (continuous_const.sub (innerSL ℝ v).continuous).max continuous_const
  have p : 0 < volume.real L := ENNReal.toReal_pos (positive hL) hL.compact.measure_lt_top.ne
  have b : (∫ _y in L, (2:ℝ)⁻¹ * depth hK v x) ≤
      ∫ y in L, f ((2:ℝ)⁻¹ • (y+x)) := by
    refine setIntegral_mono_on (integrableOn_const hL.compact.measure_lt_top.ne)
      ((c.comp (continuous_const.smul (continuous_id.add continuous_const))).continuousOn.integrableOn_compact
        hL.compact) hL.compact.measurableSet ?_
    intro y hy
    refine le_trans ?_ (le_max_left _ _)
    change 2⁻¹ * depth hK v x ≤ depth hK v ((2:ℝ)⁻¹ • (y+x))
    rw [smul_add, depth_affine hK v y x _ _ (by norm_num)]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (depth_nonneg hK v (sub hy)))
  have eq : (∫ y in L, f y) = ∫ y in L, depth hK v y :=
    setIntegral_congr_fun hL.compact.measurableSet (fun y hy => max_eq_left (depth_nonneg hK v (sub hy)))
  have d := b.trans (half hL hx c (fun _ => le_max_right _ _))
  rw [eq, centre_depth hK hL v, setIntegral_const,smul_eq_mul] at d
  apply le_of_mul_le_mul_left _ p
  linarith only [d]

end Caps

end Matheron
