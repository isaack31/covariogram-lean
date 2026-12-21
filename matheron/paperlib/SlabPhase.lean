import SlabImage

/-! Exact phase in the slab and a uniform bound for the change of
origin. The real part of the main frequency may vanish. -/
open Set MeasureTheory MeasureTheory.Measure Filter Matheron.Boundary
open scoped NNReal Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
open Tangential
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

namespace ChordFrame
variable {n : X} (F : ChordFrame n) (e : Frame) (D : Set X)
    {K : Set E} {s l a : ℝ} {v z : V}

private theorem map_change (ps : 0 < s) (pl : 0 < l) :
    Measure.map (F.change e D ps pl) volume =
      (jac e * NNReal.mk (s⁻¹*l) (by positivity)) • volume := by
  change Measure.map (F.linear e ps pl ∘ (fun x => x-F.origin e D)) volume = _
  have sub := measurePreserving_sub_right (volume : Measure E) (F.origin e D)
  rw [← Measure.map_map (F.linear e ps pl).continuous.measurable sub.measurable,
    sub.map_eq,F.linear_map]

private theorem phase (ps : 0 < s) (pl : 0 < l)
    (link : z = v + (((a:ℂ)+Complex.I)*s) • baseAxis e n) (x : E) :
    z (x-F.origin e D) = v (x-F.origin e D) -
      ((a:ℂ)+Complex.I) * ((F.change e D ps pl x).1:ℂ) := by
  rw [link,F.normal]
  change v (x-F.origin e D) + (((a:ℂ)+Complex.I)*s) * (⟪n,(e (x-F.origin e D)).1⟫:ℂ) = _
  rw [map_sub e,origin,e.apply_symm_apply,Prod.fst_sub,inner_sub_right,(F.point_coord D 0 0).2]
  push_cast
  ring

theorem represents (ps : 0 < s) (pl : 0 < l) (hk : Body K) (hd : Body D)
    (proj : Prod.fst '' (e '' K) = D) (pa : 0 ≤ a)
    (link : z = v + (((a:ℂ)+Complex.I)*s) • baseAxis e n)
    (small : ∀ x ∈ K, ‖v (x-F.origin e D)‖ < 1) :
    Represents ((F.slab e D ps pl K v).attenuate a) K z (Real.exp 1 * (s / (jac e*l))) := by
  let o := F.origin e D
  let g := F.change e D ps pl
  have pj := jac_pos e
  have ph := F.phase e D ps pl link
  refine ⟨o,s/(jac e*l),⟨g,_,rfl,F.map_change e D ps pl,?_,?_⟩,?_⟩
  · rw [NNReal.coe_mul,NNReal.coe_mk]
    field_simp
  · intro x _
    change z (x-o) = ↑(-(g x).1) * Complex.I +
      ((F.slab e D ps pl K v).exponent (g x) + (-a) • ((g x).1:ℂ))
    unfold g o
    rw [ph,F.exponent,Complex.real_smul]
    push_cast
    ring
  have bound : sSup ((fun x => (z x).re) '' K) ≤ (z o).re + 1 := by
    refine csSup_le ((hk.full.mono interior_subset).image _) ?_
    rintro _ ⟨x,hx,rfl⟩
    have nonneg : 0 ≤ (g x).1 := by
      rw [show g = F.change e D ps pl from rfl,F.normal]
      exact mul_nonneg ps.le (level_range hd
        (proj.le (mem_image_of_mem Prod.fst (mem_image_of_mem e hx))) n).1
    have lt := (Complex.re_le_norm _).trans_lt (small x hx)
    have h := congrArg Complex.re (ph x)
    rw [map_sub z,Complex.sub_re,Complex.sub_re,Complex.mul_re,Complex.add_re,Complex.I_re,
      Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero] at h
    change (z x).re ≤ _
    unfold g at nonneg
    unfold o
    linarith only [h,lt,mul_nonneg pa nonneg]
  have up : Real.exp (-(z o).re) ≤
      Real.exp 1 * Real.exp (-(sSup ((fun x => (z x).re) '' K))) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  rw [abs_of_pos (by positivity : 0 < s / ((jac e:ℝ)*l))]
  exact (mul_le_mul_of_nonneg_left up (by positivity)).trans_eq (by ring)

end ChordFrame
end Matheron.Contact
