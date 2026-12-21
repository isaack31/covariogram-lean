import JohnBounds

/-! In coordinates s=x+y the two tangents cut off a triangular cap
above y=1. Its base length is at most 0.578 and its height at most 0.155. -/
noncomputable section
namespace Matheron.FourRays

variable {c b d e : ℝ}

private theorem half_gap (n : Normals c b d e) : 1/2 ≤ b*e-c*d := by
  by_contra! h
  have hc := (le_max_left _ _).trans_lt (n.gap.trans_lt h)
  have hd := (le_max_right _ _).trans_lt (n.gap.trans_lt h)
  have k := mul_le_mul hc.le hd.le n.hd (by norm_num)
  rcases le_total b e with l|l
  · linarith only [h,k,n.unit,pow_le_pow_left₀ n.hc hc.le 2,mul_le_mul_of_nonneg_left l n.hb.le]
  · linarith only [h,k,n.other,pow_le_pow_left₀ n.hd hd.le 2,mul_le_mul_of_nonneg_left l n.he.le]

private theorem cap_estimates (n : Normals c b d e) :
    c/(1+b)+d/(1+e) ≤ 0.578 ∧ c+d ≤ 1.155*(c*e+b*d) := by
  let k := c*e+b*d
  let g := b*e-c*d
  have gap : 1/2 ≤ g := half_gap n
  have unit : k^2+g^2 = 1 := by
    calc
      _ = (c^2+b^2)*(d^2+e^2) := by unfold k g; ring
      _ = 1 := by rw [n.unit,n.other,one_mul]
  have hk : 0 ≤ k := add_nonneg (mul_nonneg n.hc n.he.le) (mul_nonneg n.hb.le n.hd)
  have w : k ≤ 0.578*(1+g) := by
    nlinarith only [unit,gap,sq_nonneg (g-1/2)]
  have sum : (c+d)^2 ≤ 2*(1-g) := by
    unfold g
    linarith only [n.unit,n.other,sq_nonneg (b-e)]
  have he := n.he
  have hb := n.hb
  constructor
  · rw [div_add_div _ _ (by positivity) (by positivity)]
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_left _ (show 0 < 1+g by linarith only [gap])
    calc
      _ = k*(1+b+e+g) := by
        unfold k g
        linear_combination -d * n.unit - c * n.other
      _ ≤ k*((1+b)*(1+e)) := mul_le_mul_of_nonneg_left (by
        unfold g
        linarith only [mul_nonneg n.hc n.hd]) hk
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_right w (show 0 ≤ (1+b)*(1+e) by positivity)]
  · change c+d ≤ 1.155*k
    have le : g ≤ 1 := by nlinarith only [unit,sq_nonneg k]
    have low := mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr gap)
    have h : (c+d)^2 ≤ (1.155*k)^2 := by
      linarith only [sum,unit,low,sq_nonneg k]
    exact le_of_sq_le_sq h (by positivity)

/-- The cap is bounded by the two lines through (l,0), (r,0)
respectively with common vertex at abscissa m. -/
structure Cap (l m r A B : ℝ) : Prop where
  left : l ≤ m
  right : m ≤ r
  rise : 0 ≤ A
  fall : 0 ≤ B
  span : r-l ≤ 0.578
  peak : A*(m-l) = B*(r-m)
  height : A*(m-l) ≤ 0.155

theorem Normals.cap (n : Normals c b d e) :
    ∃ l m r A B, Cap l m r A B ∧ ∀ x y : ℝ, 1 < y →
      c*x+b*y ≤ 1 → e*y-d*x ≤ 1 → y-1 ≤ A*(x+y-l) ∧ y-1 ≤ B*(r-(x+y)) := by
  have empty : Cap 1 1 1 0 0 := by constructor <;> norm_num
  have hb := n.hb
  have he := n.he
  rcases n.hc.eq_or_lt with h|pc
  · refine ⟨1,1,1,0,0,empty,fun x y hy l _ => ?_⟩
    have b1 : b = 1 := by nlinarith only [n.unit,h,hb,congrArg (fun u : ℝ => u^2) h]
    rw [← h,b1] at l
    exfalso
    linarith only [hy,l]
  rcases n.hd.eq_or_lt with h|pd
  · refine ⟨1,1,1,0,0,empty,fun x y hy _ r => ?_⟩
    have e1 : e = 1 := by nlinarith only [n.other,h,he,congrArg (fun u : ℝ => u^2) h]
    rw [← h,e1] at r
    exfalso
    linarith only [hy,r]
  have bc : 0 < b-c := by
    have le : e ≤ 1 := by nlinarith only [n.other,sq_nonneg d]
    linarith only [(le_max_left _ _).trans n.gap,mul_le_mul_of_nonneg_left le hb.le,mul_pos pc pd]
  let k := c*e+b*d
  have pk : 0 < k := by unfold k; positivity
  let l := 1-d/(1+e)
  let r := 1+c/(1+b)
  let A := d/(e+d)
  let B := c/(b-c)
  let m := (c+d+e-b)/k
  have pl : 0 < A := by unfold A; positivity
  have pr : 0 < B := by unfold B; positivity
  have dl : d*(1-l) = 1-e := by
    unfold l
    field_simp
    linarith only [n.other]
  have cr : c*(r-1) = 1-b := by
    unfold r
    field_simp
    linarith only [n.unit]
  have vm : A*(m-l) = (c+d)/k-1 := by
    unfold A m
    field_simp
    linear_combination k * dl
  have vn : B*(r-m) = (c+d)/k-1 := by
    unfold B m
    field_simp
    linear_combination k * cr
  have up : 1 ≤ (c+d)/k := by
    apply (le_div_iff₀ pk).mpr
    have be : b ≤ 1 := by nlinarith only [n.unit,sq_nonneg c]
    have ee : e ≤ 1 := by nlinarith only [n.other,sq_nonneg d]
    unfold k
    linarith only [mul_le_mul_of_nonneg_left ee pc.le,mul_le_mul_of_nonneg_right be pd.le]
  obtain ⟨w,z⟩ := cap_estimates n
  refine ⟨l,m,r,A,B,⟨?_,?_,pl.le,pr.le,?_,vm.trans vn.symm,?_⟩,?_⟩
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sub_nonneg.mpr up).trans_eq vm.symm) pl)
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sub_nonneg.mpr up).trans_eq vn.symm) pr)
  · unfold l r
    linarith only [w]
  · rw [vm]
    linarith only [(div_le_iff₀ pk).mpr z]
  · intro x y _ a h
    constructor
    · unfold A
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith only [dl,h]
    · unfold B
      rw [div_mul_eq_mul_div,le_div_iff₀ bc]
      linarith only [cr,a]

end Matheron.FourRays
