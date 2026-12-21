import RayBoxes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The contact strips imply the cubic constraint needed by the dyadic cover.
The horizontal strip is |x| ≤ 1. The other normals are (c,b) and (−d,e). -/

namespace Matheron.FourRays
open Real

private theorem cubic {x y c b d e : ℝ} (hx : 0 ≤ x) (hy : 1 < y)
    (hc : 0 ≤ c) (hb : 0 < b) (hd : 0 ≤ d) (he : 0 < e)
    (unit : c^2+b^2 = 1) (other : d^2+e^2 = 1)
    (gap : c ≤ b*e-c*d) (first : c*x+b*y ≤ 1) (second : e*y-d*x ≤ 1) :
    (3+x)*(x^2+y^2) ≤ 4 := by
  have bc : b ≤ 1 := by nlinarith [sq_nonneg c]
  have cc : c ≤ 1 := by nlinarith [sq_nonneg b]
  have xc : x < c := by
    by_contra! h
    nlinarith only [unit,first,mul_nonneg hc (sub_nonneg.mpr h),
      mul_pos hb (sub_pos.mpr (bc.trans_lt hy))]
  let R := x^2+y^2
  let g := b*e-c*d
  let k := c*e+b*d
  let s := e*x+d*y
  let t := c*y-b*x
  have py : 0 < y := by linarith
  have pc := hx.trans_lt xc
  have pk : 0 < k := by unfold k; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have ht : 0 ≤ t := by
    unfold t
    nlinarith only [mul_le_mul xc.le (bc.trans hy.le) hb.le hc]
  have kr : k * R ≤ s + t := by
    calc
      _ = s*(c*x+b*y)+t*(e*y-d*x) := by unfold k R s t; ring
      _ ≤ s*1+t*1 := add_le_add (mul_le_mul_of_nonneg_left first hs)
        (mul_le_mul_of_nonneg_left second ht)
      _ = _ := by ring
  have cg : c ≤ g := gap
  have gr : (1+g)*R ≤ 2 := by
    apply le_of_mul_le_mul_left _ pk
    calc
      _ = (1+g)*(k*R) := by ring
      _ ≤ (1+g)*(s+t) := mul_le_mul_of_nonneg_left kr (by linarith only [hc,cg])
      _ = (c^2+b^2+g)*s+(d^2+e^2+g)*t := by rw [unit,other]; ring
      _ = k*((c*x+b*y)+(e*y-d*x)) := by unfold g k s t; ring
      _ ≤ k*2 := mul_le_mul_of_nonneg_left (by linarith only [first,second]) pk.le
  have hr : 1 ≤ R := by unfold R; nlinarith [sq_nonneg x]
  have hr0 : 0 ≤ R := zero_le_one.trans hr
  have lo : 0 ≤ c*R-x := by nlinarith only [xc,mul_le_mul_of_nonneg_left hr hc]
  have hi : c*R-x ≤ 2-R-x := by nlinarith only [gr,mul_le_mul_of_nonneg_right cg hr0]
  have sq : (b*y)^2 ≤ (1-c*x)^2 :=
    pow_le_pow_left₀ (mul_nonneg hb.le py.le) (by linarith only [first]) _
  have low : y^2*(R-1) ≤ (c*R-x)^2 := by
    have H := mul_le_mul_of_nonneg_left sq hr0
    rw [mul_pow,show b^2 = 1-c^2 by linarith only [unit]] at H
    unfold R at H ⊢
    nlinarith only [H]
  have fin := low.trans (pow_le_pow_left₀ lo hi 2)
  unfold R at fin
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (xc.trans_le cc))
  nlinarith only [fin]

private theorem full_height {x y : ℝ} (hx : 0 ≤ x) (dom : Inside x y) : y ≤ 1.155 := by
  by_contra! h
  linarith only [dom.2 (by linarith only [h]),sq_nonneg x,
    mul_nonneg hx (add_nonneg (sq_nonneg x) (sq_nonneg y)),
    pow_le_pow_left₀ (by norm_num) h.le 2]

/-- A pair of orthogonal contacts is allowed, with both oblique
normals equal to (0,1). -/
structure Normals (c b d e : ℝ) : Prop where
  hc : 0 ≤ c
  hb : 0 < b
  hd : 0 ≤ d
  he : 0 < e
  unit : c^2+b^2 = 1
  other : d^2+e^2 = 1
  gap : max c d ≤ b*e-c*d

variable {x y c b d e a r s t : ℝ}

theorem Normals.swap (n : Normals c b d e) : Normals d e c b :=
  ⟨n.hd,n.he,n.hc,n.hb,n.other,n.unit,by rw [max_comm,mul_comm e,mul_comm d]; exact n.gap⟩

private theorem one_quadrant (n : Normals c b d e) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (circle : 1 ≤ x^2+y^2) (left : c*x+b*y ≤ 1) (right : e*y-d*x ≤ 1)
    (bands : Bands 229 a r s t) :
    sumCos x y a r s t < 0 := by
  have dom : Inside x y := ⟨circle,fun h => cubic hx h n.hc n.hb n.hd n.he n.unit n.other
    ((le_max_left _ _).trans n.gap) left right⟩
  exact quadrant hx hx' hy dom (full_height hx dom) bands

private theorem upper_half (n : Normals c b d e) (hx : |x| ≤ 1) (hy : 0 ≤ y)
    (circle : 1 ≤ x^2+y^2) (left : |c*x+b*y| ≤ 1) (right : |e*y-d*x| ≤ 1)
    (bands : Bands 229 a r s t) :
    sumCos x y a r s t < 0 := by
  rcases le_total 0 x with pos|neg
  · exact one_quadrant n pos (abs_le.mp hx).2 hy circle (abs_le.mp left).2 (abs_le.mp right).2 bands
  have flip : Bands 229 a r t s := ⟨bands.1,bands.2.1,bands.2.2.2,bands.2.2.1⟩
  have bound := one_quadrant n.swap (neg_nonneg.mpr neg) (by linarith only [(abs_le.mp hx).1])
    hy (by rwa [neg_sq]) (by linarith only [(abs_le.mp right).2])
    (by linarith only [(abs_le.mp left).2]) flip
  unfold sumCos at *
  rw [show -x+y = -(x-y) by ring,show -x-y = -(x+y) by ring] at bound
  simp only [mul_neg,Real.cos_neg] at bound
  linarith only [bound]

theorem Normals.negative (n : Normals c b d e) (hx : |x| ≤ 1)
    (circle : 1 ≤ x^2+y^2) (left : |c*x+b*y| ≤ 1) (right : |e*y-d*x| ≤ 1)
    (bands : Bands 229 a r s t) :
    sumCos x y a r s t < 0 := by
  rcases le_total 0 y with pos|neg
  · exact upper_half n hx pos circle left right bands
  have bound := upper_half n (x := -x) (by rwa [abs_neg]) (neg_nonneg.mpr neg)
    (by rwa [neg_sq,neg_sq]) (by rwa [show c*(-x)+b*(-y) = -(c*x+b*y) by ring,abs_neg])
    (by rwa [show e*(-y)-d*(-x) = -(e*y-d*x) by ring,abs_neg]) bands
  simpa only [sumCos,show -x + -y = -(x+y) by ring,show -x - -y = -(x-y) by ring,
    mul_neg,Real.cos_neg] using bound

/-- Successive angular gaps are π−β−γ, β, γ.
The orthogonal pair corresponds to β = γ = π/2. -/
def Ordered (β γ : ℝ) : Prop := π-β-γ ≤ β ∧ β ≤ γ ∧ γ ≤ π/2

def Strips (β γ x y : ℝ) : Prop :=
  |x| ≤ 1 ∧ 1 ≤ x^2+y^2 ∧ |cos β*x+sin β*y| ≤ 1 ∧ |sin γ*y-cos γ*x| ≤ 1

theorem Ordered.normals {β γ : ℝ} (ord : Ordered β γ) :
    Normals (cos β) (sin β) (cos γ) (sin γ) := by
  obtain ⟨ab,bg,g⟩ := ord
  have pa : 0 ≤ π-β-γ := by linarith only [bg,g]
  have pb : 0 < β := by linarith only [ab,g,pi_pos]
  have pg := pb.trans_le bg
  have gp : γ < π := by linarith only [g,pi_pos]
  have bp := bg.trans_lt gp
  have sign : sin β * sin γ - cos β * cos γ = cos (π-β-γ) := by
    rw [show π-β-γ = π-(β+γ) by ring,cos_pi_sub,cos_add]
    ring
  refine ⟨cos_nonneg_of_mem_Icc ⟨by linarith only [pb,pi_pos],bg.trans g⟩,
    sin_pos_of_pos_of_lt_pi pb bp,
    cos_nonneg_of_mem_Icc ⟨by linarith only [pg,pi_pos],g⟩,
    sin_pos_of_pos_of_lt_pi pg gp,cos_sq_add_sin_sq β,cos_sq_add_sin_sq γ,?_⟩
  exact (max_le (cos_le_cos_of_nonneg_of_le_pi pa bp.le ab)
    (cos_le_cos_of_nonneg_of_le_pi pa gp.le (ab.trans bg))).trans sign.ge

/-- Above height one the two oblique strips impose the cubic bound
even at interior points. -/
theorem Ordered.cap {β γ : ℝ} (ord : Ordered β γ) (hy : 1 < y)
    (left : cos β*x+sin β*y ≤ 1) (right : sin γ*y-cos γ*x ≤ 1) :
    y ≤ 1.155 ∧ |x| ≤ 0.42 := by
  have n := ord.normals
  have h : Inside |x| y := by
    refine ⟨by nlinarith only [hy,sq_nonneg |x|],fun h => ?_⟩
    rcases le_total 0 x with pos|neg
    · rw [abs_of_nonneg pos]
      exact cubic pos h n.hc n.hb n.hd n.he n.unit n.other
        ((le_max_left _ _).trans n.gap) left right
    · rw [abs_of_nonpos neg]
      have u : cos γ*(-x)+sin γ*y ≤ 1 := by linarith only [right]
      have v : sin β*y-cos β*(-x) ≤ 1 := by linarith only [left]
      exact cubic (x := -x) (neg_nonneg.mpr neg) h n.hd n.he n.hc n.hb n.other n.unit
        ((le_max_left _ _).trans n.swap.gap) u v
  refine ⟨full_height (abs_nonneg _) h,?_⟩
  by_contra! big
  have low : (3+0.42)*(0.42^2+1^2) ≤ (3+|x|)*(|x|^2+y^2) := by gcongr
  linarith only [h.2 hy,low]

theorem negative {β γ : ℝ} (ord : Ordered β γ) (p : Strips β γ x y)
    (fr : Bands 229 a r s t) : sumCos x y a r s t < 0 :=
  ord.normals.negative p.1 p.2.1 p.2.2.1 p.2.2.2 fr

end Matheron.FourRays
