import RadialSurface
import TauCeti.Geometry.Euclidean.Volume.Measure
import Mathlib.Topology.GDelta.Basic

/-! Reverse images under the normal relation are measurable for
open direction sets. At a corner, every supporting normal is allowed. -/
open TauCeti Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Surface

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)

def normalPatch (K U : Set V) : Set V :=
  {p | p ∈ K ∧ ∃ v ∈ U, ‖v‖ = 1 ∧ ∀ y ∈ K, ⟪v,y⟫ ≤ ⟪v,p⟫}

variable {K U : Set (EuclideanSpace ℝ (Fin n))}

theorem normalPatch_measurable (k : IsCompact K) (o : IsOpen U) :
    MeasurableSet (normalPatch K U) := by
  let C := (K ×ˢ sphere (0:V) 1) ∩ {z : V × V | ∀ y ∈ K, ⟪z.2,y⟫ ≤ ⟪z.2,z.1⟫}
  have closed : IsClosed {z : V × V | ∀ y ∈ K, ⟪z.2,y⟫ ≤ ⟪z.2,z.1⟫} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le (continuous_snd.inner continuous_const) (continuous_snd.inner continuous_fst)
  have hc : IsCompact C := (k.prod (isCompact_sphere _ _)).inter_right closed
  let W : Set (V × V) := Prod.snd ⁻¹' U
  have hw : IsOpen W := o.preimage continuous_snd
  have eq : normalPatch K U = Prod.fst '' (C ∩ W) := by
    ext x
    constructor
    · rintro ⟨hx,v,hv,one,sup⟩
      exact ⟨(x,v),⟨⟨⟨hx,mem_sphere_zero_iff_norm.mpr one⟩,sup⟩,hv⟩,rfl⟩
    · rintro ⟨⟨p,v⟩,⟨⟨⟨hp,one⟩,sup⟩,hv⟩,rfl⟩
      exact ⟨hp,v,hv,mem_sphere_zero_iff_norm.mp one,sup⟩
  obtain ⟨f,hf,he⟩ := hw.isClosed_compl.isGδ.eq_iInter_nat
  have cover : W = ⋃ i, (f i)ᶜ := by rw [← compl_iInter,← he,compl_compl]
  rw [eq,cover,inter_iUnion,image_iUnion]
  exact MeasurableSet.iUnion fun i => ((hc.inter_right (hf i).isClosed_compl).image
    continuous_fst).isClosed.measurableSet

theorem normalPatch_boundary : normalPatch K U ⊆ frontier K := by
  rintro x ⟨hx,u,_,hu,maxi⟩
  refine ⟨subset_closure hx,fun h => ?_⟩
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have hy : x + (r/2) • u ∈ K := sub (by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (half_pos hr).le,hu,mul_one]
    linarith)
  have bad := maxi _ hy
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu] at bad
  linarith

theorem surface_measurable_patch (hn : 2 ≤ n) (hK : Body K) (o : MeasurableSet U)
    (m : MeasurableSet (normalPatch K U)) :
    surface (body hK) U = (μHE[n-1] : Measure V) (normalPatch K U) := by
  obtain ⟨B⟩ := boundary_frame (by omega) hK
  have eq : (fun x => (B.normal x).val) ⁻¹' U =ᵐ[B.law] B.point ⁻¹' normalPatch K U := by
    filter_upwards [B.regular,B.contact] with x reg hit
    constructor
    · intro hx
      refine ⟨B.inside x,(B.normal x).val,hx,mem_sphere_zero_iff_norm.mp (B.normal x).property,?_⟩
      intro y hy
      rw [real_inner_comm (B.point x) (B.normal x).val,hit]
      change _ ≤ supportValue K 0 (B.normal x).val
      simpa using hK.le_support 0 (B.normal x).val hy
    · rintro ⟨_,v,hv,one,sup⟩
      change (B.normal x).val ∈ U
      rwa [← reg v one sup]
  have ar := congrArg (fun μ : Measure V => μ (normalPatch K U)) (B.area hn)
  rw [Measure.map_apply B.point.continuous.measurable m,
    Measure.restrict_apply m,inter_eq_self_of_subset_left normalPatch_boundary] at ar
  rw [surface,← B.image,Measure.map_apply measurable_subtype_coe o,
    Measure.map_apply B.meas (measurable_subtype_coe o)]
  exact (measure_congr eq).trans ar

theorem surface_patch (hn : 2 ≤ n) (hK : Body K) (o : IsOpen U) :
    surface (body hK) U = (μHE[n-1] : Measure V) (normalPatch K U) :=
  surface_measurable_patch hn hK o.measurableSet (normalPatch_measurable hK.compact o)

theorem surface_length {D U : Set (EuclideanSpace ℝ (Fin 2))} (hD : Body D) (o : IsOpen U) :
    surface (body hD) U = μH[1] (normalPatch D U) := by
  have e := surface_patch (by decide : 2 ≤ 2) hD o
  change surface (body hD) U = μHE[1] (normalPatch D U) at e
  rwa [Measure.euclideanHausdorffMeasure_one] at e

end Matheron.Surface
