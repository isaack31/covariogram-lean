import SquareFamily

open Set Module
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base}

private theorem rescale {r : ℝ} (hr : 0 ≤ r) : box r = r • box 1 := by
  rcases hr.eq_or_lt with e|h
  · subst r
    have n : (box 1).Nonempty := ⟨(0,0),by norm_num [box]⟩
    rw [zero_smul_set n]
    ext x
    simp [box,Prod.ext_iff]
  · unfold box
    rw [smul_set_prod,LinearOrderedField.smul_Icc h]
    simp

theorem sectionAt_chart {S : Submodule ℝ E₆} (ker : LinearMap.ker p = S)
    {x : E₆} (hx : x ∈ P) (z : E₆ →ₗ[ℝ] Base) :
    let W := directions P ⊓ S
    (z.comp W.subtype) '' sectionAt P W x = {-z x} + planeSection P p z (p x) := by
  intro W
  ext u
  constructor
  · rintro ⟨w,hw,rfl⟩
    have e : p w = 0 := LinearMap.mem_ker.mp (ker.symm ▸ w.property.2)
    exact ⟨_,rfl,_,⟨x+w,⟨hw,by rw [map_add,e,add_zero]⟩,rfl⟩,by simp⟩
  · rintro ⟨_,ha,_,⟨y,⟨hy,e⟩,rfl⟩,rfl⟩
    rw [mem_singleton_iff.mp ha]
    have m : y-x ∈ S := by rw [← ker,LinearMap.mem_ker,map_sub,e,sub_self]
    let w : W := ⟨y-x,Submodule.subset_span ⟨y,hy,x,hx,rfl⟩,m⟩
    refine ⟨w,show x+(y-x) ∈ P by simpa using hy,?_⟩
    change z (y-x) = -z x + z y
    rw [map_sub,sub_eq_neg_add]

theorem Family.scaled {S : Submodule ℝ E₆} (H : Family P p z) (ker : LinearMap.ker p = S)
    (d : finrank ℝ (directions P ⊓ S : Submodule ℝ E₆) = 2)
    (inj : Function.Injective (z.comp (directions P ⊓ S : Submodule ℝ E₆).subtype)) :
    ScaledSections P S (height.comp z) (fun x => H.data.r (p x)) := by
  let W := directions P ⊓ S
  let R : W ≃ₗ[ℝ] Base := LinearEquiv.ofInjectiveOfFinrankEq (z.comp W.subtype) inj
    (by simpa [Base,finrank_prod] using d)
  let a : Base := (0,0)
  let b : Base := (1,1)
  have non : height a ≠ height b := by norm_num [height,a,b]
  have low : (height.comp z) (R.symm a : E₆) = height a :=
    congrArg height (R.apply_symm_apply _)
  have high : (height.comp z) (R.symm b : E₆) = height b :=
    congrArg height (R.apply_symm_apply _)
  have c : Convex ℝ (box 1) := (convex_Icc _ _).prod (convex_Icc _ _)
  refine ⟨R.symm '' H.M,R.symm '' box 1,c.linear_image R.symm.toLinearMap,
    ⟨R.symm a,mem_image_of_mem _ (by norm_num [a,box]),
      R.symm b,mem_image_of_mem _ (by norm_num [b,box]),by rw [low,high];exact non⟩,?_⟩
  intro x hx
  have xp : p x ∈ H.data.D := H.base ▸ mem_image_of_mem p hx
  obtain ⟨w,_,e⟩ := H.sections (p x) xp
  have r := H.data.pos _ xp
  refine ⟨r,R.symm (-z x+w),?_⟩
  have eq : R '' sectionAt P W x = {-z x} + planeSection P p z (p x) := sectionAt_chart ker hx z
  rw [e,← add_assoc,singleton_add_singleton,rescale r] at eq
  have j := congrArg (fun U : Set Base => R.symm '' U) eq
  have back : R.symm '' (R '' sectionAt P W x) = sectionAt P W x :=
    R.toEquiv.symm_image_image _
  simpa only [back,image_add,image_singleton,image_smul_set] using j

end Matheron.Fibre.Modes
