import CapGeometry
import ExitTest

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

namespace Windows

open Caps

omit [FiniteDimensional ℝ E] in
/-- Only unit normals are needed to separate a point from a body. -/
theorem mem_of_unit (hK : Body K) {x : E}
    (h : ∀ v : E, ‖v‖ = 1 → 0 ≤ depth hK v x) : x ∈ K := by
  apply hK.mem_of_le_support
  intro u
  by_cases hu : u = 0
  · obtain ⟨p,hp⟩ := hK.full
    have d := hK.le_support 0 u (interior_subset hp)
    rw [hu,inner_zero_left] at d
    rw [hu,inner_zero_right]
    exact d
  let v := ‖u‖⁻¹ • u
  have n : ‖v‖ = 1 := by
    rw [show v = _ from rfl, norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀
      (norm_ne_zero_iff.mpr hu)]
  obtain ⟨p,hp,e,_⟩ := hK.max_support 0 v
  have l : ⟪v,x⟫ ≤ supportValue K 0 v := sub_nonneg.mp (h v n)
  rw [e,sub_zero] at l
  have r : 0 < ‖u‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hu)
  unfold v at l
  rw [real_inner_smul_left,real_inner_smul_left] at l
  have b := hK.le_support 0 u hp
  rw [sub_zero] at b
  rw [real_inner_comm]
  exact (le_of_mul_le_mul_left l r).trans b

/-- An inward displacement enters the body at a regular boundary point.
The step size is allowed to depend on the displacement. -/
theorem inward (hK : Body K) {p n w : E} (hp : p ∈ K) (hn : ‖n‖ = 1)
    (unique : ∀ v : E, ‖v‖ = 1 → depth hK v p = 0 → v = n) (hw : ⟪n,w⟫ < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • w ∈ K := by
  let U := sphere (0:E) 1 ∩ {v | 0 ≤ ⟪v,w⟫}
  have c : IsCompact U := (isCompact_sphere _ _).inter_right
    (isClosed_le continuous_const (continuous_id.inner continuous_const))
  have ne : U.Nonempty := ⟨-n,mem_sphere_zero_iff_norm.mpr ((norm_neg n).trans hn),
    show 0 ≤ ⟪-n,w⟫ by rw [inner_neg_left];exact neg_nonneg.mpr hw.le⟩
  have f : Continuous (fun v => depth hK v p) :=
    (hK.support 0).continuous.sub (continuous_id.inner continuous_const)
  obtain ⟨v,hv,m⟩ := c.exists_isMinOn ne f.continuousOn
  have l : 0 < depth hK v p := by
    refine lt_of_le_of_ne (depth_nonneg hK v hp) ?_
    intro z
    have e := unique v (mem_sphere_zero_iff_norm.mp hv.1) z.symm
    exact (not_lt.mpr (show 0 ≤ ⟪v,w⟫ from hv.2)) (e.symm ▸ hw)
  have o : Tendsto (fun t : ℝ => t * ‖w‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto (fun t : ℝ => t * ‖w‖) (𝓝 0) (𝓝 (0 * ‖w‖)) from
        (continuous_id.mul continuous_const).tendsto 0) (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin,o.eventually (gt_mem_nhds l)] with t ht he
  refine mem_of_unit hK (fun u hu => ?_)
  have eq : depth hK u (p + t • w) = depth hK u p - t * ⟪u,w⟫ := by
    rw [depth,depth,inner_add_right,real_inner_smul_right];ring
  rw [eq,sub_nonneg]
  change 0 < t at ht
  by_cases b : 0 ≤ ⟪u,w⟫
  · have bd := real_inner_le_norm u w
    rw [hu,one_mul] at bd
    exact (mul_le_mul_of_nonneg_left bd ht.le).trans (le_trans (le_of_lt he)
      (m (show u ∈ U from ⟨mem_sphere_zero_iff_norm.mpr hu,b⟩)))
  · exact (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_ge b)).trans (depth_nonneg hK u hp)

end Windows

end Matheron
