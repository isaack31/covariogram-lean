import ChordTests
import Mathlib.Analysis.Convex.Basic

/-! A planar chord in coordinates with the support point at the origin
and a second point of the body at depth H on the vertical axis. -/
namespace Matheron.Contact

theorem side_lower {D : Set (ℝ × ℝ)} (cv : Convex ℝ D)
    {H h r x d U : ℝ} (top : (0,0) ∈ D) (ctr : (0,H) ∈ D)
    (pt : (x,d) ∈ D) (ph : 0 < h) (pr : 0 < r) (deep : 2*h ≤ H)
    (px : 0 ≤ x) (pd : 0 ≤ d) (slope : d ≤ 4*r*x)
    (ub : ∀ t, (t,h) ∈ D → t ≤ U) : min x (h/r) / 4 ≤ U := by
  rcases le_or_gt h d with le | lt
  · have pos := ph.trans_le le
    have bound : h/d ≤ 1 := (div_le_one pos).mpr le
    have mem := cv top pt (sub_nonneg.mpr bound) (div_pos ph pos).le (sub_add_cancel _ _)
    have e : (1-h/d) • ((0,0) : ℝ × ℝ) + (h/d) • (x,d) = (h/d*x,h) := by
      ext <;> simp [smul_eq_mul,div_mul_cancel₀ _ pos.ne']
    rw [e] at mem
    refine le_trans ?_ (ub _ mem)
    have q : d/(4*r) ≤ x := (div_le_iff₀ (by positivity)).mpr (by linarith only [slope])
    calc
      _ ≤ h/r/4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      _ = h/d * (d/(4*r)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left q (div_pos ph pos).le
  · have pos : 0 < H-d := by linarith
    let a := (H-h)/(H-d)
    have lo : 1/2 ≤ a := (le_div_iff₀ pos).mpr (by linarith)
    have hi : a ≤ 1 := (div_le_one pos).mpr (by linarith)
    have mem := cv pt ctr (by linarith : 0 ≤ a) (sub_nonneg.mpr hi) (by ring)
    have eq : a*d + (1-a)*H = h := by unfold a; field_simp; ring
    have e : a • (x,d) + (1-a) • ((0,H) : ℝ × ℝ) = (a*x,h) := by
      ext <;> simp [smul_eq_mul,eq]
    rw [e] at mem
    exact le_trans (by linarith only [min_le_left x (h/r),mul_le_mul_of_nonneg_right lo px,px]) (ub _ mem)

theorem side_upper {r t U h x d : ℝ} (pr : 0 < r) (ph : 0 < h) (pd : 0 ≤ d)
    (ht : r/2 ≤ t) (support : t*U-h ≤ t*x-d) : U ≤ x + 2*h/r := by
  by_cases neg : U ≤ x
  · exact neg.trans (le_add_of_nonneg_right (by positivity))
  have aux := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (le_of_not_ge neg))
  rw [← sub_le_iff_le_add',le_div_iff₀ pr]
  nlinarith only [aux,support,pd]

/-- The two horizontal coordinates of the tilted support points control
the entire chord. The quantity F can be any estimate within a factor two
of their projected separation. -/
theorem cap_from_contacts {D : Set (ℝ × ℝ)} (cv : Convex ℝ D)
    {H h r U L x y d e t s F : ℝ} (top : (0,0) ∈ D) (ctr : (0,H) ∈ D)
    (ph : 0 < h) (pr : 0 < r) (deep : 2*h ≤ H) (above : ∀ p ∈ D, 0 ≤ p.2)
    (right : (x,d) ∈ D) (left : (-y,e) ∈ D)
    (ht : r/2 ≤ t) (ht' : t ≤ 4*r) (hs : r/2 ≤ s) (hs' : s ≤ 4*r)
    (maxR : ∀ p ∈ D, t*p.1-p.2 ≤ t*x-d) (maxL : ∀ p ∈ D, s*(-p.1)-p.2 ≤ s*y-e)
    (hi : (U,h) ∈ D) (lo : (-L,h) ∈ D)
    (ends : ∀ w, (w,h) ∈ D → -L ≤ w ∧ w ≤ U)
    (small : F/2 ≤ x+y) (big : x+y ≤ 2*F) :
    (1/8)*min F (h/r) ≤ U+L ∧ U+L ≤ 4*(F+h/r) := by
  have pd : 0 ≤ d := above _ right
  have pe : 0 ≤ e := above _ left
  have a : d ≤ t*x := by simpa using maxR _ top
  have b : e ≤ s*y := by simpa using maxL _ top
  have px := nonneg_of_mul_nonneg_right (pd.trans a) (by linarith : 0 < t)
  have py := nonneg_of_mul_nonneg_right (pe.trans b) (by linarith : 0 < s)
  have u := side_lower cv top ctr right ph pr deep px pd
    (a.trans (mul_le_mul_of_nonneg_right ht' px)) (fun w hw => (ends w hw).2)
  let A : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := (-(LinearMap.fst ℝ ℝ ℝ)).prod (LinearMap.snd ℝ ℝ ℝ)
  have l := side_lower (cv.linear_preimage A)
    (show (0,0) ∈ A ⁻¹' D by simpa [A] using top)
    (show (0,H) ∈ A ⁻¹' D by simpa [A] using ctr)
    (show (y,e) ∈ A ⁻¹' D from left) ph pr deep py pe (b.trans (mul_le_mul_of_nonneg_right hs' py))
    (U := L) (fun w hw => by
      have m := (ends (-w) hw).1
      linarith)
  have u' := side_upper pr ph pd ht (U := U) (maxR _ hi)
  have hL : s*L-h ≤ s*y-e := by simpa using maxL _ lo
  have l' := side_upper pr ph pe hs hL
  have pos := div_pos ph pr
  constructor
  · have m := min_le_left F (h/r)
    have n := min_le_right F (h/r)
    rcases le_total x (h/r) with hx|hx
    · rw [min_eq_left hx] at u
      rcases le_total y (h/r) with hy|hy
      · rw [min_eq_left hy] at l
        linarith only [m,small,u,l]
      · rw [min_eq_right hy] at l
        linarith only [n,pos,u,l,px]
    · rw [min_eq_right hx] at u
      linarith only [n,pos,u,l,le_min py pos.le]
  · rw [mul_div_assoc] at u' l'
    linarith only [u',l',big,px,py]

end Matheron.Contact
