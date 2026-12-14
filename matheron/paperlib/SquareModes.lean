import FibreIntegral

open Set MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Square
local notation "Plane" => ℝ × ℝ
variable {A : Set Plane} {t : ℂ}

private def α (t : ℂ) (r : ℝ) :=
  Complex.exp t * Complex.exp (-(t*r)) - Complex.exp (-t) * Complex.exp (t*r)

private def β (t : ℂ) (r : ℝ) := Complex.exp (t*r) - Complex.exp (-(t*r))

private theorem segment {B : Set ℝ} (k : IsCompact B) (v : Convex ℝ B)
    (ht : t ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    (Complex.exp t - Complex.exp (-t)) * moment t (B + Icc (-r) r) =
      α t r * moment t B + β t r * moment t (B + unitSegment) := by
  have d := neg_le_self hr
  rw [extrusion k v isCompact_Icc (convex_Icc _ _) t,unitSegment,
    Icc_add_Icc d (show (-1:ℝ) ≤ 1 by norm_num),
    interval_moment ht d,interval_moment ht (add_le_add d (show (-1:ℝ) ≤ 1 by norm_num))]
  simp only [α,β,Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_one,mul_add,mul_neg,
    mul_one,Complex.exp_add]
  field_simp
  ring

def vertical (r : ℝ) : Set Plane := ({0} : Set ℝ) ×ˢ Icc (-r) r
def horizontal (r : ℝ) : Set Plane := Icc (-r) r ×ˢ ({0} : Set ℝ)

theorem section_add (A : Set Plane) (r x : ℝ) :
    slice (A + vertical r) x = slice A x + Icc (-r) r := by
  ext y
  constructor
  · rintro ⟨⟨a,b⟩,h,⟨c,d⟩,⟨hc,hd⟩,e⟩
    change c = 0 at hc
    change (a+c,b+d) = (x,y) at e
    rw [hc,add_zero] at e
    cases e
    exact ⟨b,h,d,hd,rfl⟩
  · rintro ⟨b,h,d,hd,rfl⟩
    exact ⟨(x,b),h,(0,d),⟨rfl,hd⟩,Prod.ext (add_zero _) rfl⟩

/-- Laplace integral at equal frequencies in both coordinates. -/
def diag (A : Set Plane) (t : ℂ) := Z A (t • Complex.ofRealCLM) t

private theorem along_y (k : IsCompact A) (v : Convex ℝ A) (ht : t ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) :
    (Complex.exp t - Complex.exp (-t)) * diag (A + vertical r) t =
      α t r * diag A t + β t r * diag (A + vertical 1) t := by
  let f := t • Complex.ofRealCLM
  have c (a) : IsCompact (A + vertical a) :=
    k.add (isCompact_singleton.prod isCompact_Icc)
  have w (x) : (Complex.exp t - Complex.exp (-t)) * weight (A + vertical r) f t x =
      α t r * weight A f t x + β t r * weight (A + vertical 1) f t x := by
    simp only [weight,section_add]
    have e := segment (slice_compact k x) (slice_convex v x) ht hr
    rw [unitSegment] at e
    linear_combination Complex.exp (f x) * e
  obtain ⟨i,z⟩ := separate k f t
  obtain ⟨j,u⟩ := separate (c 1) f t
  unfold diag
  rw [(separate (c r) f t).2,z,u,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_add (i.const_mul _) (j.const_mul _)]
  exact integral_congr_ae (Filter.Eventually.of_forall w)

private def swap : Plane ≃ₗ[ℝ] Plane := LinearEquiv.prodComm ℝ ℝ ℝ

private theorem swap_diag (k : IsCompact A) (t : ℂ) : diag (swap '' A) t = diag A t := by
  let g (p : Plane) := Complex.exp (t*p.1+t*p.2)
  change (∫ p in swap '' A, g p) = ∫ p in A, g p
  rw [Measure.volume_eq_prod,← integral_indicator (show IsCompact (swap '' A) from k.image continuous_swap).measurableSet,
    ← integral_indicator k.measurableSet,← integral_prod_swap (A.indicator g)]
  apply integral_congr_ae
  filter_upwards with p
  have e : p ∈ swap '' A ↔ p.swap ∈ A := by
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact hq
    · exact fun h => ⟨p.swap,h,rfl⟩
  by_cases h : p.swap ∈ A <;> simp [e,h,g,add_comm]

private theorem along_x (k : IsCompact A) (v : Convex ℝ A) (ht : t ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) :
    (Complex.exp t - Complex.exp (-t)) * diag (A + horizontal r) t =
      α t r * diag A t + β t r * diag (A + horizontal 1) t := by
  have e (b : ℝ) : swap '' (A + horizontal b) = swap '' A + vertical b := by
    rw [image_add]
    congr 1
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy.2,hy.1⟩
    · exact fun h => ⟨x.swap,⟨h.2,h.1⟩,rfl⟩
  have y := along_y (A := swap '' A) (k.image continuous_swap)
    (v.linear_image swap.toLinearMap) ht hr
  have c (b) : IsCompact (A + horizontal b) := k.add (isCompact_Icc.prod isCompact_singleton)
  rw [← e,← e,swap_diag k,swap_diag (c r),swap_diag (c 1)] at y
  exact y

private theorem expand (a b x y A B C D : ℂ) (h : x*y = 1) :
    (a*y-b*x) * ((a*y-b*x)*A + (x-y)*B) +
      (x-y) * ((a*y-b*x)*C + (x-y)*D) =
    (b^2*A-b*(B+C)+D)*x^2 + (-2*a*b*A+(a+b)*(B+C)-2*D) +
      (a^2*A-a*(B+C)+D)*y^2 := by
  linear_combination (-2*a*b*A+(a+b)*(B+C)-2*D) * h

/-- Numerators before multiplying by the common scalar. These are
continuous at zero even when the common planar summand is singular. -/
def numerators (A : Set Plane) (t : ℂ) : ℂ × ℂ × ℂ :=
  let a := Complex.exp t
  let b := Complex.exp (-t)
  let U := diag A t
  let V := diag (A + horizontal 1) t
  let Y := diag (A + vertical 1) t
  let Z := diag (A + vertical 1 + horizontal 1) t
  (b^2*U-b*(V+Y)+Z, -2*a*b*U+(a+b)*(V+Y)-2*Z, a^2*U-a*(V+Y)+Z)

def coefficients (A : Set Plane) (t : ℂ) : ℂ × ℂ × ℂ :=
  let h := t^2/(Complex.exp t - Complex.exp (-t))^2
  let u := numerators A t
  (h*u.1,h*u.2.1,h*u.2.2)

/-- Two successive one-dimensional extrusions give a three-term
formula with coefficients independent of r. The common summand may be
a segment or a point. Coordinates send the parallelogram to a square. -/
theorem formula (k : IsCompact A) (v : Convex ℝ A)
    (ht : t ≠ 0) (nz : Complex.exp t ≠ Complex.exp (-t)) :
    ∀ r : ℝ, 0 ≤ r →
      t^2 * diag (A + (Icc (-r) r ×ˢ Icc (-r) r)) t =
        (coefficients A t).1 * Complex.exp (2*t*r) + (coefficients A t).2.1 +
          (coefficients A t).2.2 * Complex.exp (-(2*t*r)) := by
  let d := Complex.exp t - Complex.exp (-t)
  let a := Complex.exp t
  let b := Complex.exp (-t)
  let U := diag A t
  let V := diag (A + horizontal 1) t
  let Y := diag (A + vertical 1) t
  let Z := diag (A + vertical 1 + horizontal 1) t
  let h := t^2/d^2
  intro r hr
  change _ = h * (b^2*U-b*(V+Y)+Z) * Complex.exp (2*t*r) +
    h * (-2*a*b*U+(a+b)*(V+Y)-2*Z) + h * (a^2*U-a*(V+Y)+Z) * Complex.exp (-(2*t*r))
  have box : Icc (-r) r ×ˢ Icc (-r) r = horizontal r + vertical r := by
    ext x
    constructor
    · intro hx
      exact ⟨(x.1,0),⟨hx.1,rfl⟩,(0,x.2),⟨rfl,hx.2⟩,Prod.ext (add_zero _) (zero_add _)⟩
    · rintro ⟨⟨p,q⟩,⟨hp,hq⟩,⟨u,w⟩,⟨hu,hw⟩,rfl⟩
      change q = 0 at hq
      change u = 0 at hu
      exact ⟨by simpa [hu] using hp,by simpa [hq] using hw⟩
  have row := along_y (A := A + horizontal r) (k.add (isCompact_Icc.prod isCompact_singleton))
    (v.add ((convex_Icc _ _).prod (convex_singleton _))) ht hr
  rw [add_right_comm A (horizontal r) (vertical 1)] at row
  have col := along_x k v ht hr
  have cross := along_x (A := A + vertical 1) (k.add (isCompact_singleton.prod isCompact_Icc))
    (v.add ((convex_singleton _).prod (convex_Icc _ _))) ht hr
  have eq : h * d^2 = t^2 := div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr nz))
  rw [box,← add_assoc,← eq,mul_assoc,pow_two,mul_assoc]
  unfold d
  rw [row,mul_add,mul_left_comm _ (α t r),col,mul_left_comm _ (β t r),cross]
  have pos : Complex.exp (2*t*r) = Complex.exp (t*r)^2 := by
    rw [mul_assoc, two_mul,Complex.exp_add,pow_two]
  have neg : Complex.exp (-(2*t*r)) = Complex.exp (-(t*r))^2 := by
    rw [mul_assoc,two_mul,neg_add,Complex.exp_add,pow_two]
  rw [pos,neg,show α t r = a * Complex.exp (-(t*r)) - b * Complex.exp (t*r) from rfl,β,
    expand a b (Complex.exp (t*r)) (Complex.exp (-(t*r))) U V Y Z
      (by rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero])]
  ring

theorem three_terms (k : IsCompact A) (v : Convex ℝ A)
    (ht : t ≠ 0) (nz : Complex.exp t ≠ Complex.exp (-t)) :
    ∃ a b c : ℂ, ∀ r : ℝ, 0 ≤ r →
      t^2 * diag (A + (Icc (-r) r ×ˢ Icc (-r) r)) t =
        a * Complex.exp (2*t*r) + b + c * Complex.exp (-(2*t*r)) :=
  ⟨_,_,_,formula k v ht nz⟩

end Matheron.Fibre.Square
