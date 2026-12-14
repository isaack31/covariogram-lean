import TiltExcess
import BoundaryMinimum

/-! The area of a thickened section descends to the planar projection.
Its positive superlevel sets are compact images of compact sets. -/
open Set Module MeasureTheory Filter
open scoped Pointwise Topology ENNReal Classical
noncomputable section
namespace Matheron.Boundary
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K P Q : Set E₆} {p : E₆ →ₗ[ℝ] Plane}
  {T : Set ↥(directions P ⊓ directions Q : Submodule ℝ E₆)}

theorem projected_body (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (ker : LinearMap.ker p = directions Q) : Body (p '' P) := by
  have sur : Function.Surjective p := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have h := p.finrank_range_add_finrank_ker
    rw [ker,dq,finrank_euclideanSpace_fin] at h
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨x,hx⟩ := hK.full.mono interior_subset
  rw [sum] at hx
  obtain ⟨_,_,a,ha,_⟩ := hx
  have same (w) (hw : w ∈ Q) : p w = p a := by
    have h : w-a ∈ directions Q := Submodule.subset_span ⟨w,hw,a,ha,rfl⟩
    rwa [← ker,LinearMap.mem_ker,map_sub,sub_eq_zero] at h
  refine ⟨v.linear_image p,k.image p.continuous_of_finiteDimensional,?_⟩
  have op : IsOpenMap (fun x => p x - p a) :=
    (Homeomorph.subRight (p a)).isOpenMap.comp (p.isOpenMap_of_finiteDimensional sur)
  apply (hK.full.image (fun x => p x - p a)).mono
  apply (op.image_interior_subset K).trans
  apply interior_mono
  rw [sum]
  rintro _ ⟨_,⟨u,hu,w,hw,rfl⟩,rfl⟩
  exact ⟨u,hu,by simp [map_add,same w hw]⟩

def baseArea (P : Set E₆) (p : E₆ →ₗ[ℝ] Plane) {W : Submodule ℝ E₆}
    (T : Set W) (y : Plane) : ℝ :=
  if h : y ∈ p '' P then area P T (Classical.choose h) else 0

theorem baseArea_eq (ker : LinearMap.ker p = directions Q) (x) (hx : x ∈ P) :
    baseArea P p T (p x) = area P T x := by
  have same (a : E₆) (ha : a ∈ P) (e : p a = p x) : area P T a = area P T x := by
    have diff : a - x ∈ directions Q := by
      rw [← ker,LinearMap.mem_ker,map_sub,e,sub_self]
    exact area_eq_of_sub_mem ⟨Submodule.subset_span ⟨a,ha,x,hx,rfl⟩,diff⟩
  have h := mem_image_of_mem p hx
  rw [baseArea,dite_eq_left h]
  exact same _ (Classical.choose_spec h).1 (Classical.choose_spec h).2

theorem baseArea_usc (k : IsCompact P) (kt : IsCompact T)
    (ker : LinearMap.ker p = directions Q) : UpperSemicontinuous (baseArea P p T) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro b
  by_cases h : b ≤ 0
  · have eq : baseArea P p T ⁻¹' Ici b = univ := by
      apply eq_univ_of_forall
      intro y
      change b ≤ baseArea P p T y
      unfold baseArea
      split
      · exact h.trans measureReal_nonneg
      · exact h
    rw [eq]; exact isClosed_univ
  · have eq : baseArea P p T ⁻¹' Ici b = p '' {x | x ∈ P ∧ b ≤ area P T x} := by
      ext y
      change b ≤ baseArea P p T y ↔ _
      constructor
      · unfold baseArea
        split
        · rename_i hy
          intro le
          exact ⟨_,⟨(Classical.choose_spec hy).1,le⟩,(Classical.choose_spec hy).2⟩
        · exact fun le => (h le).elim
      · rintro ⟨x,⟨hx,le⟩,rfl⟩
        rwa [baseArea_eq ker x hx]
    rw [eq]
    exact ((compact_superlevel k kt b).image p.continuous_of_finiteDimensional).isClosed

theorem excess_integrable (k : IsCompact P) (kt : IsCompact T)
    (ker : LinearMap.ker p = directions Q) (c : ℝ) :
    IntegrableOn (fun y => baseArea P p T y - c) (p '' P) := by
  have kd := k.image p.continuous_of_finiteDimensional
  have usc := baseArea_usc k kt ker
  obtain ⟨M,bd⟩ := (usc.upperSemicontinuousOn _).bddAbove_of_isCompact kd
  have hi : IntegrableOn (baseArea P p T) (p '' P) := by
    refine IntegrableOn.of_bound kd.measure_lt_top usc.measurable.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem kd.measurableSet] with y hy
    have pos : 0 ≤ baseArea P p T y := by rw [baseArea,dite_eq_left hy]; exact measureReal_nonneg
    rw [Real.norm_of_nonneg pos]
    exact bd (mem_image_of_mem _ hy)
  exact hi.sub (integrableOn_const kd.measure_lt_top.ne)

end Matheron.Boundary
