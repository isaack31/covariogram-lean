import MomentFamily

open Set Module MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base} {C D : Set Base} {a b : ℝ}
  {e : E₆ ≃ₗ[ℝ] Chart} {u v : Base} {k : Moments.Kernel}

private theorem shift_integral (h : IsCompact C) (n : ℕ) {w : Base} (hw : height w = 0) :
    (∫ y in (fun x => x - w) '' C, heightPower n y) = ∫ y in C, heightPower n y := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let f := fun y => y - w
  have pres : MeasurePreserving f := measurePreserving_sub_right volume w
  have hc : Continuous f := continuous_id.sub continuous_const
  have hi : Function.Injective f := fun x y e => sub_left_inj.mp e
  have m := setIntegral_map (μ := volume) (g := f) (h.image hc).measurableSet
    (f := heightPower n) (show Continuous (heightPower n) by unfold heightPower;fun_prop).aestronglyMeasurable
    pres.measurable.aemeasurable
  rw [pres.map_eq,Set.preimage_image_eq _ hi] at m
  rw [m]
  apply integral_congr_ae
  filter_upwards with y
  have j : height (f y) = height y := by unfold f;rw [map_sub,hw,sub_zero]
  have r : ((f y).1 : ℂ) + (f y).2 = (y.1 : ℂ) + y.2 := by
    exact_mod_cast (show (f y).1 + (f y).2 = y.1 + y.2 from j)
  simp only [heightPower,r]

private theorem shifted_fibre (he : ∀ t, e t = ((p t,q t),z t))
    (gp : ∀ w ∈ P, q w = u) (fq : ∀ w ∈ Q, p w = v) (x y d : Base) :
    fibre ((fun t => e t - ((v,u),d)) '' (P+Q)) (x,y) =
      (fun w => w - d) '' (planeSection P p z x + planeSection Q q z y) := by
  rw [← fibre_add he gp fq]
  have f (t : E₆) : e t - ((v,u),d) =
      ((e t - ((v,u),0)).1,(e t - ((v,u),0)).2 - d) := by apply Prod.ext <;> simp
  ext w
  constructor
  · rintro ⟨t,ht,eq⟩
    dsimp only at eq
    rw [f,Prod.mk.injEq] at eq
    exact ⟨_,⟨t,ht,Prod.ext eq.1 rfl⟩,eq.2⟩
  · rintro ⟨_,⟨t,ht,j⟩,rfl⟩
    dsimp only at j
    exact ⟨t,ht,by dsimp only; rw [f,j]⟩

theorem Copies.moments (F : Copies P p z C a) (G : Copies Q q z D b)
    (law : Lift.Formula C D k) (he : ∀ t, e t = ((p t,q t),z t))
    (gp : ∀ w ∈ P, q w = u) (fq : ∀ w ∈ Q, p w = v) :
    SectionMoments F.data G.data k ((fun t => e t - ((v,u),(a+b,0))) '' (P+Q)) := by
  rintro n ⟨x,y⟩
  rw [shifted_fibre he gp fq]
  by_cases h : (x,y) ∈ F.data.D ×ˢ G.data.D
  · obtain ⟨l,hl,j⟩ := F.sections _ h.1
    obtain ⟨m,hm,i⟩ := G.sections _ h.2
    let w : Base := (a+b,0) - (l+m)
    have hw : height w = 0 := by
      unfold w
      rw [map_sub,map_add,hl,hm,show height (a+b,0) = a+b+0 from rfl]
      ring
    rw [indicator_of_mem h,j,i,add_add_add_comm,singleton_add_singleton,singleton_add,image_image]
    have tr : (fun r : Base => l+m+r-(a+b,0)) = fun r => r-w := by
      funext r
      unfold w
      abel
    rw [tr,shift_integral ((F.shape.compact.smul _).add (G.shape.compact.smul _)) _ hw]
    exact law n _ _ (F.data.pos _ h.1) (G.data.pos _ h.2)
  · have j : planeSection P p z x + planeSection Q q z y = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro w ⟨_,⟨t,⟨ht,rfl⟩,_⟩,_,⟨s,⟨hs,rfl⟩,_⟩,_⟩
      exact h ⟨F.base ▸ mem_image_of_mem p ht,G.base ▸ mem_image_of_mem q hs⟩
    rw [indicator_of_notMem h,j,image_empty,setIntegral_empty]

end Matheron.Fibre.Modes
