import JohnGaps
import PaperLib.Analysis.Normed.SubmultiplicativeRay
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Extract three ordered contact directions in John position. The
trace-free test v ⊗ v − w ⊗ w finds a contact in each closed 90° arc. -/
open InnerProductSpace Real Set Module
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron.FourRays

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

private theorem orthogonal_chart (dim : finrank ℝ E = 2) :
    ∃ ν : E ≃L[ℝ] (ℝ × ℝ), ∀ x y, ⟪x,y⟫_ℝ = (ν x).1*(ν y).1+(ν x).2*(ν y).2 := by
  let b := (stdOrthonormalBasis ℝ E).reindex (finCongr dim)
  let ν := (b.toBasis.equivFun.trans (LinearEquiv.finTwoArrow ℝ ℝ)).toContinuousLinearEquiv
  refine ⟨ν,fun x y => ?_⟩
  change ⟪x,y⟫_ℝ = b.toBasis.equivFun x 0*b.toBasis.equivFun y 0 +
    b.toBasis.equivFun x 1*b.toBasis.equivFun y 1
  simp only [Module.Basis.equivFun_apply,b.coe_toBasis_repr_apply,b.repr_apply_apply]
  rw [← b.sum_inner_mul_inner,Fin.sum_univ_two,real_inner_comm x (b 0),real_inner_comm x (b 1)]

private theorem small_angle {c s : ℝ} (unit : c^2+s^2 = 1) (pos : 0 ≤ c)
    (big : s^2 ≤ c^2) : ∃ φ : ℝ, |φ| ≤ π/4 ∧ cos φ = c ∧ sin φ = s := by
  have hc : cos (arcsin s) = c := by
    rw [cos_arcsin,show 1-s^2 = c^2 by linarith only [unit],sqrt_sq pos]
  have hs : s^2 ≤ 1 := by linarith only [unit,sq_nonneg c]
  refine ⟨arcsin s,?_,hc,sin_arcsin (by nlinarith only [hs]) (by nlinarith only [hs])⟩
  have le : |arcsin s| ≤ π := abs_le.mpr ⟨by linarith [neg_pi_div_two_le_arcsin s,pi_pos],
    by linarith [arcsin_le_pi_div_two s,pi_pos]⟩
  by_contra! h
  have lt := cos_lt_cos_of_nonneg_of_le_pi (by positivity) le h
  rw [cos_abs,hc,cos_pi_div_four] at lt
  nlinarith only [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),unit,big,
    pow_lt_pow_left₀ lt pos (show 2 ≠ (0:ℕ) by decide)]

def ContactAngles (K : Set E) (ν : E ≃L[ℝ] (ℝ × ℝ)) : Set ℝ :=
  {t | ∀ p ∈ K, |cos t*(ν p).1 + sin t*(ν p).2| ≤ 1}

omit [FiniteDimensional ℝ E] in
private theorem contact_direction {K : Set E} {ν : E ≃L[ℝ] (ℝ × ℝ)}
    (coord : ∀ x y, ⟪x,y⟫_ℝ = (ν x).1*(ν y).1+(ν x).2*(ν y).2)
    (t : ℝ) (u : E) (unit : ‖u‖ = 1)
    (touch : ∀ p ∈ K, |⟪p,u⟫_ℝ| ≤ 1)
    (pos : 0 ≤ cos t*(ν u).1 + sin t*(ν u).2)
    (big : (cos t*(ν u).2 - sin t*(ν u).1)^2 ≤ (cos t*(ν u).1 + sin t*(ν u).2)^2) :
    ∃ a ∈ ContactAngles K ν, |a-t| ≤ π/4 := by
  have un : (ν u).1^2+(ν u).2^2 = 1 := by
    rw [sq,sq,← coord,real_inner_self_eq_norm_sq,unit,one_pow]
  obtain ⟨φ,le,c,s⟩ := small_angle (by
    calc
      _ = (cos t^2+sin t^2)*((ν u).1^2+(ν u).2^2) := by ring
      _ = 1 := by rw [cos_sq_add_sin_sq,un,one_mul]) pos big
  refine ⟨t+φ,fun p hp => ?_,by rwa [add_sub_cancel_left]⟩
  rw [cos_add,sin_add,c,s,show cos t*(cos t*(ν u).1+sin t*(ν u).2) -
    sin t*(cos t*(ν u).2-sin t*(ν u).1) = (ν u).1 by
      linear_combination (ν u).1 * (cos_sq_add_sin_sq t)]
  rw [show sin t*(cos t*(ν u).1+sin t*(ν u).2)+cos t*(cos t*(ν u).2-sin t*(ν u).1) =
    (ν u).2 by linear_combination (ν u).2 * (cos_sq_add_sin_sq t)]
  simpa only [coord,mul_comm (ν p).1,mul_comm (ν p).2] using touch p hp

theorem ordered_chart {K : Set E} (dim : finrank ℝ E = 2)
    (cv : Convex ℝ K) (kt : IsCompact K) (sym : ∀ p ∈ K, -p ∈ K)
    (j : Convex.IsAffineJohnPosition K) :
    ∃ ν : E ≃L[ℝ] (ℝ × ℝ), (∀ p, (ν p).1^2+(ν p).2^2 = ‖p‖^2) ∧
      Aligned (ContactAngles K ν) := by
  obtain ⟨ν,coord⟩ := orthogonal_chart dim
  have : Nontrivial E := ν.symm.injective.nontrivial
  refine ⟨ν,fun p => by rw [sq,sq,← coord,real_inner_self_eq_norm_sq],aligned_contacts ?_ ?_ ?_⟩
  · simp only [ContactAngles,ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const
  · intro t h
    constructor <;> intro p hp <;>
      simpa only [cos_add_pi,sin_add_pi,cos_sub_pi,sin_sub_pi,neg_mul,← neg_add,abs_neg]
        using h p hp
  intro t
  let v := ν.symm (cos t,sin t)
  let w := ν.symm (-sin t,cos t)
  let H := rankOne ℝ v v - rankOne ℝ w w
  have tr : 0 ≤ LinearMap.trace ℝ E H := by
    change 0 ≤ LinearMap.trace ℝ E ((rankOne ℝ v v).toLinearMap - (rankOne ℝ w w).toLinearMap)
    rw [map_sub,trace_rankOne,trace_rankOne,coord,coord]
    simp only [v,w,ContinuousLinearEquiv.apply_symm_apply]
    linarith
  obtain ⟨u,hu,h⟩ := j.exists_contact_inner_apply_add_nonneg cv kt H tr 0
  have big : ⟪w,u⟫_ℝ^2 ≤ ⟪v,u⟫_ℝ^2 := by
    simp only [H,sub_apply,rankOne_apply,inner_sub_right,inner_smul_right,
      real_inner_comm v u,real_inner_comm w u,inner_zero_left,add_zero] at h
    linarith only [h]
  have touch (p) (hp : p ∈ K) : |⟪p,u⟫_ℝ| ≤ 1 := by
    have low := hu.2 _ (sym p hp)
    rw [inner_neg_left] at low
    exact abs_le.mpr ⟨by linarith only [low],hu.2 _ hp⟩
  rw [coord,coord] at big
  simp only [v,w,ContinuousLinearEquiv.apply_symm_apply,neg_mul,neg_add_eq_sub] at big
  rcases le_total 0 (cos t*(ν u).1 + sin t*(ν u).2) with pos|neg
  · exact contact_direction coord t u hu.1 touch pos big
  apply contact_direction coord t (-u) (by rw [norm_neg,hu.1])
  · intro p hp
    rw [inner_neg_right,abs_neg]; exact touch p hp
  · simp only [map_neg,Prod.fst_neg,Prod.snd_neg]
    linarith only [neg]
  · simp only [map_neg,Prod.fst_neg,Prod.snd_neg]
    nlinarith only [big]

end Matheron.FourRays
