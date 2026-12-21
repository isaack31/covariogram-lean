import PhaseIncrement

/-! A backward induction on the number of mesh cells. The reciprocal
secants decrease in either sign regime. Their variation is absorbed in
the boundary term, leaving only the mesh size times total variation. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Matheron.Contact.Oscillation

variable {ψ : ℝ → ℝ} {a b L U : ℝ}

def q (ψ : ℝ → ℝ) (x y : ℝ) := (y-x)/(ψ y-ψ x)

structure Mesh (ψ : ℝ → ℝ) (a b L U : ℝ) : Prop where
  meas : Measurable ψ
  order : MonotoneOn ψ (Icc a b) ∨ AntitoneOn ψ (Icc a b)
  ne : ∀ x y, a ≤ x → x < y → y ≤ b → ψ y - ψ x ≠ 0
  upper : ∀ x y, a ≤ x → x < y → y ≤ b → q ψ x y ≤ U
  lower : ∀ x y, a ≤ x → x < y → y ≤ b → L ≤ q ψ x y
  dec : ∀ x y z, a ≤ x → x < y → y < z → z ≤ b → q ψ y z ≤ q ψ x y

namespace Mesh
variable (s : Mesh ψ a b L U)
include s

theorem variation {x y z : ℝ} (ax : a ≤ x) (xy : x ≤ y) (yz : y ≤ z) (zb : z ≤ b) :
    |ψ y - ψ x| + |ψ z - ψ y| = |ψ z - ψ x| := by
  have hx : x ∈ Icc a b := ⟨ax,xy.trans (yz.trans zb)⟩
  have hy : y ∈ Icc a b := ⟨ax.trans xy,yz.trans zb⟩
  have hz : z ∈ Icc a b := ⟨hy.1.trans yz,zb⟩
  rcases s.order with m|m
  · rw [abs_of_nonneg (sub_nonneg.mpr (m hx hy xy)),
      abs_of_nonneg (sub_nonneg.mpr (m hy hz yz)),
      abs_of_nonneg (sub_nonneg.mpr (m hx hz (xy.trans yz)))]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr (m hx hy xy)),
      abs_of_nonpos (sub_nonpos.mpr (m hy hz yz)),
      abs_of_nonpos (sub_nonpos.mpr (m hx hz (xy.trans yz)))]
    ring

private theorem estimate {h : ℝ} (ph : 0 < h) (n : ℕ) {y r : ℝ} (ay : a ≤ y) (yb : y ≤ b)
    (len : y-a ≤ (n:ℝ)*h) (ru : r ≤ U)
    (before : ∀ x, a ≤ x → x < y → r ≤ q ψ x y) :
    ‖integral ψ a y - (r:ℂ) * E (ψ y)‖ ≤ |U| + U - r + 5*h*|ψ y-ψ a| := by
  induction n generalizing y r with
  | zero =>
    have e : y = a := by norm_num at len; linarith
    simp only [e, integral, intervalIntegral.integral_same, mul_zero, zero_sub, norm_neg,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_E, mul_one, sub_self, abs_zero,
      add_zero]
    exact abs_le.mpr ⟨by linarith [neg_le_abs U], by linarith [le_abs_self U]⟩
  | succ n ih =>
    rcases ay.eq_or_lt with hz|lt
    · exact ih ay yb (by rw [hz,sub_self]; positivity) ru before
    let x := max a (y-h)
    have ax : a ≤ x := le_max_left _ _
    have xy : x < y := max_lt lt (sub_lt_self _ ph)
    have size : y-x ≤ h := by linarith [show y-h ≤ x from le_max_right _ _]
    have prev : x-a ≤ (n:ℝ)*h := by
      push_cast at len
      exact sub_le_iff_le_add.mpr (max_le (by linarith [show 0 ≤ (n:ℝ)*h by positivity])
        (by linarith))
    let p := q ψ x y
    have le : r ≤ p := before x ax xy
    have H := ih ax (xy.le.trans yb) prev (s.upper x y ax xy yb)
      (fun z hz zx => s.dec z x y hz zx xy yb)
    have C := cell s.meas xy (s.ne x y ax xy yb) (fun u hu => by
      linarith only [s.variation ax hu.1 hu.2 yb, abs_nonneg (ψ y-ψ u)])
    have eq : integral ψ a y = integral ψ a x + integral ψ x y := by
      unfold integral
      rw [← intervalIntegral.integral_add_adjacent_intervals (integrable s.meas a x)
        (integrable s.meas x y), mul_add]
    have E₀ : integral ψ a y - (r:ℂ)*E (ψ y) =
        (integral ψ a x - (p:ℂ)*E (ψ x)) +
        (integral ψ x y - (p:ℂ)*(E (ψ y)-E (ψ x))) + ↑(p-r:ℝ) * E (ψ y) := by
      rw [eq, Complex.ofReal_sub]
      ring
    rw [E₀]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr le)]
    apply (add_le_add (add_le_add H C) le_rfl).trans
    rw [← s.variation le_rfl ax xy.le yb]
    change |U| + U - p + _ + _ + _ ≤ _
    linarith only [mul_le_mul_of_nonneg_right size (abs_nonneg (ψ y-ψ x))]

theorem bound (ab : a < b) : ‖integral ψ a b‖ ≤ |U| + U - L + |L| := by
  have lu := (s.lower a b le_rfl ab le_rfl).trans (s.upper a b le_rfl ab le_rfl)
  have every (h : ℝ) (ph : 0 < h) :
      ‖integral ψ a b‖ ≤ |U| + U - L + 5*h*|ψ b-ψ a| + |L| := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/h)
    have e := s.estimate ph n ab.le le_rfl ((div_lt_iff₀ ph).mp hn).le lu
      (fun x hx xb => s.lower x b hx xb le_rfl)
    have r := norm_sub_norm_le (integral ψ a b) ((L:ℂ)*E (ψ b))
    rw [norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs] at r
    linarith only [r,e]
  have c : Continuous (fun h => |U| + U - L + 5*h*|ψ b-ψ a| + |L|) := by fun_prop
  simpa using ge_of_tendsto (c.continuousWithinAt (x := 0) (s := Ioi 0))
    (eventually_mem_nhdsWithin.mono fun h hh => every h hh)

end Mesh

end Matheron.Contact.Oscillation
