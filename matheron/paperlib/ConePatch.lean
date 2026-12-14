import ConeRegular
import DepthChart

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal Pointwise
noncomputable section
namespace Matheron.Surface
open Tails
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
variable {K : Set (EuclideanSpace ℝ (Fin n))}


variable {hK : Body K}
namespace BoundaryFrame
variable (B : BoundaryFrame hK)

open Caps

/-- A compact graph of contact pairs carrying all but ε of the actual
boundary law. Build the graph by the closed contact equation on a compact
set of regular points, with no global continuity assumption on normals. -/
theorem regular_patch {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ P : Patch hK, B.law {z | (B.point z,B.dir z) ∉ P.graph} < ε := by
  let good := {z : S | depth hK (B.dir z) (B.point z) = 0 ∧
    ∀ v : V, ‖v‖ = 1 → depth hK v (B.point z) = 0 → v = B.dir z}
  have full : ∀ᵐ z ∂B.law, z ∈ good := by
    filter_upwards [B.contact,B.regular] with z eq reg
    constructor
    · rw [depth,real_inner_comm]
      exact sub_eq_zero.mpr eq.symm
    intro v hv c
    refine reg v hv (fun x hx => ?_)
    have d := depth_nonneg hK v hx
    unfold depth at c d
    linarith
  obtain ⟨N,sub,mn,zero⟩ := exists_measurable_superset_of_null (ae_iff.mp full)
  obtain ⟨C,hC,comp,small⟩ := mn.compl.exists_isCompact_sdiff_lt
    (measure_ne_top B.law _) he
  have reg (z) (hz : z ∈ C) : z ∈ good := by
    by_contra bad
    exact hC hz (sub bad)
  let G := ((B.point '' C) ×ˢ sphere (0:V) 1) ∩ {a : V × V | depth hK a.2 a.1 = 0}
  have cg : IsCompact G := ((comp.image B.point.continuous).prod
    (isCompact_sphere _ _)).inter_right (isClosed_eq
      (((hK.support 0).continuous.comp continuous_snd).sub
        (continuous_snd.inner continuous_fst)) continuous_const)
  have inside (a) (ha : a ∈ G) : a.1 ∈ K := by
    obtain ⟨z,_,e⟩ := ha.1.1
    rw [← e]; exact B.inside z
  have unique (a) (ha : a ∈ G) (v) (hv : ‖v‖ = 1) (d : depth hK v a.1 = 0) : v = a.2 := by
    obtain ⟨z,hz,e⟩ := ha.1.1
    have r := (reg z hz).2
    exact (r v hv (by rw [e];exact d)).trans
      (r a.2 (mem_sphere_zero_iff_norm.mp ha.1.2) (by rw [e];exact ha.2)).symm
  refine ⟨⟨G,cg,inside,fun _ h => mem_sphere_zero_iff_norm.mp h.1.2,
    fun _ h => h.2,unique⟩,?_⟩
  have cover : {z | (B.point z,B.dir z) ∉ G} ⊆ (Nᶜ \ C) ∪ N := by
    intro z h
    by_cases hz : z ∈ N
    · exact Or.inr hz
    refine Or.inl ⟨hz,fun m => ?_⟩
    exact h ⟨⟨⟨z,m,rfl⟩,(B.normal z).property⟩,(reg z m).1⟩
  apply lt_of_le_of_lt (measure_mono cover)
  exact lt_of_le_of_lt (measure_union_le _ _) (by rwa [zero,add_zero])

end BoundaryFrame

end Matheron.Surface
