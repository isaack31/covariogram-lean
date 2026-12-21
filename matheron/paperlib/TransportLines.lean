import ModelLines

/-! One boundary probability is transported for all transversal
directions at once. The exponential phase of the translation never
vanishes, so both zero conditions descend to the original plane. -/
open Set MeasureTheory Module Filter Matheron.Contact Matheron.Liu Matheron.FourRays
open scoped Pointwise RealInnerProductSpace Topology
noncomputable section
namespace Matheron.Boundary
variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {C T : Set X}

theorem SharedLines.pull (e : X ≃L[ℝ] Y) (v : Y) (k : IsCompact T)
    (test : SharedLines (shifted (e '' C) v) (shifted (e '' T) v)) : SharedLines C T := by
  let h := e.toHomeomorph.trans (Homeomorph.subRight v)
  have bd : h '' frontier T = frontier (shifted (e '' T) v) := by
    rw [h.image_frontier,shifted,image_image]
    rfl
  let b : ↥(frontier (shifted (e '' T) v)) → ↥(frontier T) := fun y =>
    ⟨h.symm y,by
      have mem : (y : Y) ∈ h '' frontier T := by rw [bd];exact y.property
      obtain ⟨x,hx,hxy⟩ := mem
      rw [← hxy,h.symm_apply_apply]
      exact hx⟩
  have cb : Continuous b := (h.symm.continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨μ,prob,all⟩ := test
  refine ⟨μ.map b,⟨by rw [Measure.map_apply cb.measurable MeasurableSet.univ];simp⟩,?_⟩
  intro ξ sep
  let ψ := ξ.comp e.symm.toContinuousLinearMap
  have eq (x : X) : ψ (e x - v) = ξ x - ψ v := by
    rw [map_sub]
    simp [ψ]
  obtain ⟨p,hp,q,hq,ne⟩ := sep
  obtain ⟨z,area,boundary⟩ := all ψ
    ⟨e p-v,⟨e p,⟨p,hp,rfl⟩,rfl⟩,e q-v,⟨e q,⟨q,hq,rfl⟩,rfl⟩,by rwa [eq,eq,ne_eq,sub_left_inj]⟩
  refine ⟨z,?_,?_⟩
  · let w := z • (Complex.ofRealCLM.comp ψ)
    have zero : Fibre.laplace (e '' T) w = 0 := by
      have tr := Fibre.translate_laplace (k.image e.continuous) w v
      change Fibre.laplace ((fun y => y-v) '' (e '' T)) w = 0 at area
      exact (mul_eq_zero.mp (tr.symm.trans area)).resolve_left (Complex.exp_ne_zero _)
    obtain ⟨c,_,lin⟩ := Fibre.linear_laplace e
    have comp : w.comp e.toContinuousLinearMap = z • (Complex.ofRealCLM.comp ξ) := by
      ext1 x
      change z * (ψ (e x) : ℂ) = z * (ξ x : ℂ)
      simp [ψ]
    have t := lin k w
    rw [comp,zero,mul_zero] at t
    exact t
  · have meas : Continuous (fun p : ↥(frontier T) => Complex.exp (z * ξ p)) := by fun_prop
    rw [integral_map cb.measurable.aemeasurable meas.aestronglyMeasurable]
    have changeVar (y : ↥(frontier (shifted (e '' T) v))) :
        Complex.exp (z * ξ (b y)) = Complex.exp (z * ψ v) * Complex.exp (z * ψ y) := by
      have inv : ξ (b y) = ψ v + ψ y := by
        change ψ ((y : Y) + v) = _
        rw [map_add,add_comm]
      rw [inv,Complex.ofReal_add,mul_add,Complex.exp_add]
    simp_rw [changeVar]
    rw [integral_const_mul,boundary,mul_zero]

end Matheron.Boundary
