import ChordRepresentation
import ChordExtraction

/-! Perspective sends a nonnegative concave function on the open unit
interval to one on the positive half-line. Its hinges pull back to tents.
The two affine terms at the endpoints are kept separately. -/
open MeasureTheory Set
noncomputable section
namespace Matheron.Contact

def tent (s t : ℝ) := min t (s*(1-t))

private theorem perspective_concave {L : ℝ → ℝ} (cc : ConcaveOn ℝ (Ioo 0 1) L) :
    ConcaveOn ℝ (Ioi 0) (fun x => (1+x)*L (x/(1+x))) := by
  have inside (x : ℝ) (px : 0 < x) : x/(1+x) ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb eq
  have px : 0 < x := hx
  have py : 0 < y := hy
  let d := 1+(a*x+b*y)
  have pd : 0 < d := by unfold d; positivity
  have sum : a*(1+x)/d+b*(1+y)/d = 1 := by
    rw [← add_div,div_eq_iff pd.ne']
    unfold d
    linarith
  have h := cc.2 (inside x px) (inside y py)
    (show 0 ≤ a*(1+x)/d by positivity) (show 0 ≤ b*(1+y)/d by positivity) sum
  simp only [smul_eq_mul] at h ⊢
  have arg : a*(1+x)/d*(x/(1+x)) + b*(1+y)/d*(y/(1+y)) = (a*x+b*y)/d := by
    field_simp
  rw [arg,div_mul_eq_mul_div,div_mul_eq_mul_div (b*(1+y)),← add_div,div_le_iff₀ pd] at h
  change _ ≤ d*L ((a*x+b*y)/d)
  linarith only [h]

theorem tent_representation {L : ℝ → ℝ} (cc : ConcaveOn ℝ (Ioo 0 1) L)
    (nn : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ L t) :
    ∃ P : CurvatureProfile, SFinite P.κ ∧ P.height 1 = 2*L (1/2) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, L t = P.m*(1-t) + P.b*t + ∫ s, tent s t ∂P.κ := by
  let F (x : ℝ) := (1+x)*L (x/(1+x))
  have pos (x : ℝ) (px : 0 < x) : 0 ≤ F x :=
    mul_nonneg (by positivity) (nn _ ⟨by positivity,
      (div_lt_one (by positivity)).mpr (by linarith)⟩)
  have cv := perspective_concave cc
  obtain ⟨P,sf,rep⟩ := represent_profile cv (profile_monotone cv pos) pos
  refine ⟨P,sf,?_,fun t ht => ?_⟩
  · rw [rep 1 zero_lt_one]
    norm_num
  have pt := ht.1
  have small := sub_pos.mpr ht.2
  let x := t/(1-t)
  have px : 0 < x := div_pos pt small
  have tx : (1-t)*x = t := mul_div_cancel₀ _ small.ne'
  have one : (1-t)*(1+x) = 1 := by linarith only [tx]
  have e : x/(1+x) = t := (div_eq_iff (by positivity : 1+x ≠ 0)).mpr (by linarith only [tx])
  have cut (s : ℝ) : tent s t = (1-t)*min x s := by
    rw [tent,mul_min_of_nonneg _ _ small.le,tx,mul_comm (1-t) s]
  have a := congrArg (fun z : ℝ => (1-t)*z) (rep x px)
  change (1-t)*P.height x = (1-t)*((1+x)*L (x/(1+x))) at a
  rw [e,← mul_assoc,one,one_mul,CurvatureProfile.height] at a
  simp_rw [cut]
  rw [integral_const_mul,← a]
  linear_combination P.b * tx

end Matheron.Contact
