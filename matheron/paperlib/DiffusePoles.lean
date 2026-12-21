import AtomicFaces
import DiffusePatch
import ConePatch
import TangentChords
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! On a compact subset of positive excess, every front contact is
regular and both supporting faces are singletons. -/
open Matheron.Caps Matheron.Boundary
open Set MeasureTheory Filter Metric Matheron.Surface
open scoped ENNReal Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
variable {D : Set X}

variable {n : X}

theorem unique_face (hD : Body D) (hn : ‖n‖ = 1) (zero : surface (body hD) {n} = 0) :
    (normalPatch D {n}).Subsingleton := by
  rw [length_atom hD hn] at zero
  intro x hx y hy
  let f := dist x
  have lip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun a b => by
    simpa [f,Real.dist_eq,dist_comm x a,dist_comm x b] using abs_dist_sub_le a b x
  have cv : Convex ℝ (normalPatch D {n}) := by
    have e : normalPatch D {n} = {p ∈ D | ∀ q ∈ D, ⟪n,q⟫ ≤ ⟪n,p⟫} := by
      ext p
      simp [normalPatch,hn]
    rw [e]
    intro a ha b hb u v pu pv uv
    refine ⟨hD.convex ha.1 hb.1 pu pv uv,fun q hq => ?_⟩
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    simpa only [← add_mul,uv,one_mul] using add_le_add
      (mul_le_mul_of_nonneg_left (ha.2 _ hq) pu) (mul_le_mul_of_nonneg_left (hb.2 _ hq) pv)
  have incl : Icc 0 (dist x y) ⊆ f '' (normalPatch D {n}) := by
    have h := cv.isPreconnected.intermediate_value hx hy lip.continuous.continuousOn
    simpa only [f,dist_self] using h
  have small := (measure_mono incl).trans (lip.hausdorffMeasure_image_le zero_le_one _)
  rw [zero,mul_zero,hausdorffMeasure_real,Real.volume_Icc,sub_zero] at small
  exact dist_le_zero.mp (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp small))

def GoodPoles (D : Set X) (n : X) :=
  (∃ p ∈ D, supportsAt D p n ∧ RegularPole D p n) ∧ (normalPatch D {-n}).Subsingleton

private theorem regular_at (hD : Body D) (G : Patch hD) {p : X}
    (hp : (p,n) ∈ G.graph) (hn : ‖n‖ = 1)
    (atom : surface (body hD) {n} = 0 ∧ surface (body hD) {-n} = 0) : GoodPoles D n := by
  have first := unique_face hD hn atom.1
  have inside : p ∈ D := G.inside (p,n) hp
  have eq : hD.support 0 n = ⟪n,p⟫ := sub_eq_zero.mp (G.support (p,n) hp)
  have peak : supportsAt D p n := by
    intro y hy
    rw [← eq]
    change ⟪n,y⟫ ≤ supportValue D 0 n
    simpa only [sub_zero] using hD.le_support 0 n hy
  refine ⟨⟨p,inside,peak,?_,?_⟩,unique_face hD (by rwa [norm_neg]) atom.2⟩
  · intro y hy ey
    apply first (show y ∈ normalPatch D {n} from ?_) (show p ∈ normalPatch D {n} from ?_)
    · exact ⟨hy,n,rfl,hn,fun w hw => (peak w hw).trans_eq ey.symm⟩
    exact ⟨inside,n,rfl,hn,peak⟩
  intro v hv maxv
  apply G.regular (p,n) hp v (mem_sphere_zero_iff_norm.mp hv)
  change hD.support 0 v - ⟪v,p⟫ = 0
  apply sub_eq_zero.mpr
  obtain ⟨y,hy,ey,_⟩ := hD.max_support 0 v
  rw [sub_zero] at ey
  change supportValue D 0 v = ⟪v,p⟫
  refine le_antisymm (ey.trans_le (maxv _ hy)) ?_
  simpa only [sub_zero] using hD.le_support 0 v inside

theorem regular_subset (hD : Body D) {S : Set X} (k : IsCompact S)
    (sub : S ⊆ sphere (0:X) 1) (nz : surface (body hD) S ≠ 0)
    (atom : ∀ u ∈ S, surface (body hD) {u} = 0 ∧ surface (body hD) {-u} = 0) :
    ∃ T ⊆ S, IsCompact T ∧ surface (body hD) T ≠ 0 ∧ ∀ u ∈ T, GoodPoles D u := by
  obtain ⟨B⟩ := boundary_frame (by decide : 1 ≤ 2) hD
  obtain ⟨G,small⟩ := B.regular_patch nz
  let U := Prod.snd '' G.graph
  have ku : IsCompact U := G.compact.image continuous_snd
  have miss : surface (body hD) (S \ U) < surface (body hD) S := by
    let m := k.measurableSet.diff ku.measurableSet
    refine lt_of_le_of_lt ?_ small
    rw [surface,← B.image,Measure.map_apply measurable_subtype_coe m,
      Measure.map_apply B.meas (measurable_subtype_coe m)]
    apply measure_mono
    intro z hz h
    exact (show B.dir z ∉ U from hz.2) ⟨_,h,rfl⟩
  have pos : surface (body hD) (S ∩ U) ≠ 0 := by
    intro h
    have d := measure_inter_add_sdiff (μ := surface (body hD)) S ku.measurableSet
    rw [h,zero_add] at d
    exact miss.ne d
  refine ⟨S ∩ U,inter_subset_left,k.inter_right ku.isClosed,pos,?_⟩
  rintro _ ⟨hs,⟨p,n⟩,hp,rfl⟩
  exact regular_at hD G hp (mem_sphere_zero_iff_norm.mp (sub hs)) (atom _ hs)

end Matheron.Contact.Facet
