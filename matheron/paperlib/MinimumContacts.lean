import ChartLeading
import FibreTilts
import TransformCoordinates

/-! A geometric condition for a common leading form. The common shape
belongs to the four-dimensional fibres of the body itself. -/
open Set MeasureTheory Filter Matheron.Contact Matheron.Boundary
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Liu

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

variable {K : Set E} {H : Set V}

theorem baseAxis_real (e : Frame) (a : X) : ∃ v, baseAxis e a = axis v := by
  let p := (ContinuousLinearMap.fst ℝ X Y).comp e.toContinuousLinearMap
  let l := (innerSL ℝ a).comp p
  refine ⟨(InnerProductSpace.toDual ℝ E).symm l,?_⟩
  ext1 x
  change (l x : ℂ) = (⟪(InnerProductSpace.toDual ℝ E).symm l,x⟫:ℂ)
  rw [InnerProductSpace.toDual_symm_apply]

def verticalPart (e : Frame) (u : V) : Y →L[ℝ] ℂ :=
  (u.comp e.symm.toContinuousLinearMap).comp (ContinuousLinearMap.inr ℝ X Y)

theorem minimum_trace_zero (e : Frame) (hK : Body K) (hD : Body (Prod.fst '' (e '' K)))
    (a x : X) (face : ∀ y ∈ Prod.fst '' (e '' K), ⟪a,y⟫ = hD.support 0 a → y = x)
    (low : ∀ y ∈ Prod.fst '' (e '' K),
      volume.real (sec4 (e '' K) x) ≤ volume.real (sec4 (e '' K) y))
    {T : Set Y} (hT : Body T) (s : Y)
    (copy : sec4 (e '' K) x = (fun z => z - s) '' T)
    (u : V) (w : ℂ) (decay : Tendsto (fun t => tiltTrace K (baseAxis e a) u t w) atTop (𝓝 0)) :
    ray T (verticalPart e u) w = 0 := by
  obtain ⟨c,nz,lim⟩ := min_fibre_limit e hK hD a x face low
  have den := lim 0
  simp only [zero_add] at den
  have tend := decay.mul den
  rw [zero_mul] at tend
  have z : c * fibreIntegral (e '' K) (fibreWeight e (w • u)) x = 0 := by
    refine tendsto_nhds_unique (lim (w • u)) (tend.congr' ?_)
    refine Eventually.of_forall fun t => ?_
    have ne : exponentialTransform K ((t:ℂ) • baseAxis e a) ≠ 0 := by
      obtain ⟨y,real⟩ := baseAxis_real e a
      rw [real,axis_scale,real_normalizer]
      exact Complex.ofReal_ne_zero.mpr (hK.laplace_pos _).ne'
    dsimp only [tiltTrace]
    rw [← mul_div_assoc,div_mul_cancel₀ _ ne]
  rw [weight_sep,copy] at z
  have i := (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left nz)).resolve_left
    (Complex.exp_ne_zero _)
  change Fibre.laplace ((fun z => z - s) '' T) (w • verticalPart e u) = 0 at i
  rw [Fibre.translate_laplace hT.compact] at i
  have vanish : exponentialTransform T (w • verticalPart e u) = 0 :=
    (mul_eq_zero.mp i).resolve_left (Complex.exp_ne_zero _)
  rw [ray,vanish,mul_zero]

/-- At uncountably many real slopes in a chart, there is a unique
exposed base point. The fibre there is a translate of a common body of
minimum volume. There is no inclusion condition on the other fibres. -/
def MinimumContacts (K : Set E) (H : Set V) : Prop :=
  ∃ (e : Frame) (T : Set Y) (L : SlopeChart H) (S : Set ℂ),
    Body T ∧ ¬ S.Countable ∧ ∀ z ∈ S, ∃ (a x : X) (s : Y),
      L.dir z = baseAxis e a ∧ x ∈ Prod.fst '' (e '' K) ∧
      (∀ y ∈ Prod.fst '' (e '' K), ⟪a,y⟫ = supportValue (Prod.fst '' (e '' K)) 0 a → y = x) ∧
      (∀ y ∈ Prod.fst '' (e '' K), volume.real (sec4 (e '' K) x) ≤ volume.real (sec4 (e '' K) y)) ∧
      sec4 (e '' K) x = (fun t => t - s) '' T

theorem MinimumContacts.tilts (h : MinimumContacts K H) (hK : Body K) :
    CommonTilts K H := by
  obtain ⟨e,T,L,S,hT,many,contacts⟩ := h
  have hD : Body (Prod.fst '' (e '' K)) := by
    let p : E →ₗ[ℝ] X := (LinearMap.fst ℝ X Y).comp e.toLinearEquiv.toLinearMap
    have sur : Function.Surjective p := fun x => ⟨e.symm (x,0),by simp [p]⟩
    rw [image_image]
    exact ⟨hK.convex.linear_image p,hK.compact.image p.continuous_of_finiteDimensional,
      (hK.full.image p).mono ((p.isOpenMap_of_finiteDimensional sur).image_interior_subset K)⟩
  refine ⟨L,fun u => ?_⟩
  let f := ray T (verticalPart e u)
  have an := Complex.analyticOnNhd_univ_iff_differentiable.mpr (ray_valid hT (verticalPart e u)).entire
  have count : {w | f w = 0}.Countable := by
    rcases an.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with z | z
    · exact (one_ne_zero ((ray_zero hT _).symm.trans (z (mem_univ 0)))).elim
    have hc : {w | f w = 0}ᶜ ∈ Filter.codiscrete ℂ := z
    exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (compl_mem_codiscrete_iff.mp hc).2
  refine ⟨S,_,many,count,fun z hz => ?_⟩
  obtain ⟨a,x,s,eq,_,face,low,copy⟩ := contacts z hz
  rw [eq]
  exact ⟨baseAxis_real e a,minimum_trace_zero e hK hD a x face low hT s copy u⟩

end Matheron.Liu
