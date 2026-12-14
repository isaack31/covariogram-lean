import WallFrame

open Set Metric MeasureTheory Filter ConvexBody
open scoped Pointwise RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Wall
open Mean Surface
open Module Fibre.Modes
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {P Q : Set E₆} (c : Frame P Q)
local notation "W" => (directions P ⊓ directions Q : Submodule ℝ E₆)

/-- The vertical coordinate is a linear chart on the common plane. -/
def vertical (r : finrank ℝ W = 2) : W ≃ₗ[ℝ] Plane :=
  LinearEquiv.ofInjectiveOfFinrankEq (c.z.comp (W).subtype) (by
    intro x y he
    have a (v : W) : c.p v = 0 := LinearMap.mem_ker.mp (c.kp.symm ▸ v.property.2)
    have b (v : W) : c.q v = 0 := LinearMap.mem_ker.mp (c.kq.symm ▸ v.property.1)
    apply Subtype.ext
    apply c.inj
    change ((c.p x,c.q x),c.z x) = ((c.p y,c.q y),c.z y)
    rw [a x,a y,b x,b y,show c.z x = c.z y from he]) (by simp [r,Plane])

theorem section_image (r : finrank ℝ W = 2) {x : E₆} (hx : x ∈ P) :
    slice (c.flat '' P) (c.p x) = {c.z x} + (vertical c r '' sectionAt P W x) := by
  ext w
  constructor
  · rintro ⟨y,hy,eq⟩
    have ey : c.p y = c.p x := congrArg Prod.fst eq
    have u : y-x ∈ W := ⟨Submodule.subset_span ⟨y,hy,x,hx,rfl⟩,by
      change y-x ∈ directions Q
      rw [← c.kp,LinearMap.mem_ker,map_sub,ey,sub_self]⟩
    refine ⟨c.z x,rfl,_,⟨⟨y-x,u⟩,?_,rfl⟩,?_⟩
    · change x+(y-x) ∈ P
      rwa [add_sub_cancel]
    · change c.z x+c.z (y-x) = w
      rw [map_sub,add_sub_cancel]
      exact congrArg Prod.snd eq
  · rintro ⟨a,ha,_,⟨u,hu,rfl⟩,rfl⟩
    refine ⟨x+u,hu,?_⟩
    change (c.p (x+u),c.z (x+u)) = (c.p x,a+c.z u)
    have p : c.p u = 0 := LinearMap.mem_ker.mp (c.kp.symm ▸ u.property.2)
    rw [map_add,map_add,p,add_zero,mem_singleton_iff.mp ha]

theorem enlarged_slice (b : Base ≃ₗ[ℝ] Plane) (T : ConvexBody Plane)
    (r : finrank ℝ W = 2) {x : E₆} (hx : x ∈ P) :
    slice (coordinates b '' enlarged c T) (b (c.p x)) =
      c.z x +ᵥ (vertical c r '' (sectionAt P W x + (vertical c r).symm '' (T : Set Plane))) := by
  have eq : slice (coordinates b '' enlarged c T) (b (c.p x)) =
      slice (enlarged c T) (c.p x) := by
    ext w
    change (coordinates b (c.p x,w) ∈ coordinates b '' enlarged c T) ↔ _
    exact (coordinates b).injective.mem_set_image
  rw [eq,enlarged,slice_grow,section_image c r hx,add_assoc,image_add,image_image]
  simp only [LinearEquiv.apply_symm_apply,image_id',singleton_add]
  rfl

/-- The area scale depends only on the vertical chart, not on the
particular section or its choice of origin. -/
theorem uniform (k : IsCompact P) (n : P.Nonempty) (b : Base ≃ₗ[ℝ] Plane)
    (T : ConvexBody Plane) (r : finrank ℝ W = 2)
    (full : (interior (enlarged c T)).Nonempty) {a : ℝ}
    (constant : ∀ x ∈ base (coordinates b '' enlarged c T),
      fibre (coordinates b '' enlarged c T) x = a) : UniformVolume P (directions Q) := by
  let J := coordinates b '' enlarged c T
  have l : IsCompact J := (grow_compact (k.image c.flat.continuous_of_finiteDimensional)
    T.isCompact).image (coordinates b).toLinearMap.continuous_of_finiteDimensional
  have ha : a ≠ 0 := by
    intro z
    have zero (x : Plane) : volume.real (slice J x) = 0 := by
      by_cases h : x ∈ base J
      · exact (constant x h).trans z
      · rw [not_nonempty_iff_eq_empty.mp (mt mem_base.mpr h),measureReal_empty]
    have hi : (interior J).Nonempty :=
      (full.image (coordinates b)).mono
        ((coordinates b).toContinuousLinearEquiv.isOpenMap.image_interior_subset _)
    have hp : 0 < volume.real J := ENNReal.toReal_pos
      ((isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)).ne'
      l.measure_lt_top.ne
    simp_rw [(slices l).2,zero,integral_zero] at hp
    exact lt_irrefl _ hp
  let f := vertical c r
  let U := f.symm '' (T : Set Plane)
  have kt : IsCompact U := T.isCompact.image f.symm.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨d,pos,jac⟩ := Frame.affine_volume f.symm 0
  have area (x) (hx : x ∈ P) : a = d * volume.real (sectionAt P W x + U) := by
    have mem : b (c.p x) ∈ base J := by
      unfold J
      rw [enlarged_base]
      exact mem_image_of_mem (b.toLinearMap.comp c.p) hx
    rw [← constant _ mem,fibre,enlarged_slice c b T r hx,measureReal_def,measure_vadd]
    have t := jac (((section_compact k W x).add kt).image f.toLinearMap.continuous_of_finiteDimensional)
    change volume.real (f '' (sectionAt P W x + U)) =
      d * volume.real ((fun u => f.symm u - 0) '' (f '' (sectionAt P W x + U))) at t
    simpa only [sub_zero,image_image,f.symm_apply_apply,image_id'] using! t
  obtain ⟨x,hx⟩ := n
  refine ⟨x,hx,U,kt,T.convex.linear_image f.symm.toLinearMap,T.nonempty.image _,?_,?_⟩
  · intro y
    apply ha
    rw [area x hx,measureReal_def,y,ENNReal.toReal_zero,mul_zero]
  · intro y hy
    have e := mul_left_cancel₀ pos.ne' ((area y hy).symm.trans (area x hx))
    exact (ENNReal.toReal_eq_toReal_iff' ((section_compact k W y).add kt).measure_lt_top.ne
      ((section_compact k W x).add kt).measure_lt_top.ne).mp e

end Matheron.Wall
