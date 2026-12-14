import HorizontalDensity

open Set MeasureTheory
noncomputable section
namespace Matheron.Fibre.Modes
variable {D : Set Base} {g : Base → Triple}

def column (D : Set Base) (g : Base → Triple) (f : Test) : Triple :=
  (horizontal D (fun x => (g x).1) f, horizontal D (fun x => (g x).2.1) f,
    horizontal D (fun x => (g x).2.2) f)

def SummableOn (D : Set Base) (g : Base → Triple) : Prop :=
  IntegrableOn (fun x => (g x).1) D ∧ IntegrableOn (fun x => (g x).2.1) D ∧
    IntegrableOn (fun x => (g x).2.2) D

theorem SummableOn.continuous (h : SummableOn D g) (k : IsCompact D) :
    Continuous (column D g) :=
  (continuous_iff_continuousAt.mpr fun x => (entire_horizontal k h.1 x (mem_univ _)).continuousAt).prodMk
    ((continuous_iff_continuousAt.mpr fun x => (entire_horizontal k h.2.1 x (mem_univ _)).continuousAt).prodMk
      (continuous_iff_continuousAt.mpr fun x => (entire_horizontal k h.2.2 x (mem_univ _)).continuousAt))

private theorem pair_column (k : IsCompact D) (h : SummableOn D g) (p : Triple) (f : Test) :
    pair p (column D g f) = horizontal D (fun x => pair p (g x)) f := by
  simp only [pair,column,horizontal,mul_add]
  simp_rw [mul_left_comm _ p.1, mul_left_comm _ p.2.1, mul_left_comm _ p.2.2]
  have i := (tilted_integrable k h.1 f).const_mul p.1
  have j := (tilted_integrable k h.2.1 f).const_mul p.2.1
  have l := (tilted_integrable k h.2.2 f).const_mul p.2.2
  have ij : Integrable (fun x => p.1 * (Complex.exp (f x) * (g x).1) +
      p.2.1 * (Complex.exp (f x) * (g x).2.1)) (volume.restrict D) := i.add j
  rw [integral_add ij l,integral_add i j,integral_const_mul,integral_const_mul,
    integral_const_mul]

/-- Spanning can be checked on the actual densities on the interior;
a relation between the transforms would invert to the same relation. -/
theorem full_column (k : IsCompact D) (i : SummableOn D g)
    (cont : ∀ x ∈ interior D, ContinuousAt g x)
    (span : ∀ p : Triple, (∀ x ∈ interior D, pair p (g x) = 0) → p = 0) :
    Full (column D g) := by
  intro p hp
  have j : IntegrableOn (fun x => pair p (g x)) D :=
    ((i.1.const_mul p.1).add (i.2.1.const_mul p.2.1)).add (i.2.2.const_mul p.2.2)
  simp_rw [pair_column k i]
  refine ⟨entire_horizontal k j,?_⟩
  by_contra! h
  apply hp
  apply span
  intro x hx
  have c := cont x hx
  exact density_zero k j h hx (by unfold pair;fun_prop)

def modes (c r : Base → ℝ) (t : ℂ) (x : Base) : Triple :=
  (Complex.exp (t*c x) * Complex.exp (2*t*r x), Complex.exp (t*c x),
    Complex.exp (t*c x) * Complex.exp (-(2*t*r x)))

def Varies (D : Set Base) (r : Base → ℝ) : Prop :=
  ∃ x ∈ interior D, ∃ y ∈ interior D, ∃ z ∈ interior D,
    r x ≠ r y ∧ r x ≠ r z ∧ r y ≠ r z

private theorem quadratic (p : Triple) (x y z : ℂ)
    (a : x ≠ y) (b : x ≠ z) (c : y ≠ z)
    (u : p.1*x^2+p.2.1*x+p.2.2 = 0) (v : p.1*y^2+p.2.1*y+p.2.2 = 0)
    (w : p.1*z^2+p.2.1*z+p.2.2 = 0) : p = 0 := by
  have l : p.1*(x+y)+p.2.1 = 0 := by
    apply (mul_eq_zero.mp (show (x-y)*(p.1*(x+y)+p.2.1) = 0 by
      linear_combination u-v)).resolve_left (sub_ne_zero.mpr a)
  have m : p.1*(x+z)+p.2.1 = 0 := by
    apply (mul_eq_zero.mp (show (x-z)*(p.1*(x+z)+p.2.1) = 0 by
      linear_combination u-w)).resolve_left (sub_ne_zero.mpr b)
  have p1 := (mul_eq_zero.mp (show p.1*(y-z) = 0 by
    linear_combination l-m)).resolve_right (sub_ne_zero.mpr c)
  simp only [p1,zero_mul,zero_add] at l
  simp only [p1,l,zero_mul,zero_add] at u
  exact Prod.ext p1 (Prod.ext l u)

/-- Three distinct scales suffice. A positive real part prevents
aliasing, so no hypothesis about an interval of frequencies is needed. -/
theorem full_modes {c r : Base → ℝ} {t : ℂ} (ht : 0 < t.re)
    (k : IsCompact D) (i : SummableOn D (modes c r t))
    (cc : ∀ x ∈ interior D, ContinuousAt c x) (cr : ∀ x ∈ interior D, ContinuousAt r x)
    (h : Varies D r) : Full (column D (modes c r t)) := by
  apply full_column k i
  · intro x hx
    have uc := cc x hx
    have ur := cr x hx
    unfold modes
    fun_prop
  intro p hz
  let e (x : Base) := Complex.exp (2*t*r x)
  have inj {x y : Base} (ne : r x ≠ r y) : e x ≠ e y := by
    intro eq
    have j := congrArg (fun w : ℂ => ‖w‖) eq
    simp [e,Complex.norm_exp,Complex.mul_re] at j
    exact ne (j.resolve_right ht.ne')
  have poly (x) (hx : x ∈ interior D) : p.1*e x^2+p.2.1*e x+p.2.2 = 0 := by
    have m := hz x hx
    simp only [pair,modes,Complex.exp_neg] at m
    change p.1 * (Complex.exp (t*c x) * e x) + p.2.1 * Complex.exp (t*c x) +
      p.2.2 * (Complex.exp (t*c x) * (e x)⁻¹) = 0 at m
    have n : e x ≠ 0 := Complex.exp_ne_zero _
    have nn := Complex.exp_ne_zero (t*c x)
    field_simp at m
    rw [mul_zero] at m
    have rel := (mul_eq_zero.mp m).resolve_left nn
    linear_combination rel
  obtain ⟨x,hx,y,hy,z,hz,a,b,d⟩ := h
  exact quadratic p _ _ _ (inj a) (inj b) (inj d) (poly x hx) (poly y hy) (poly z hz)

/-- The area and first two scale moments have full horizontal rank. -/
theorem full_powers {r : Base → ℝ} (k : IsCompact D)
    (i : SummableOn D (fun x => ((r x : ℂ)^2,(r x : ℂ)^1,(r x : ℂ)^0)))
    (cr : ∀ x ∈ interior D, ContinuousAt r x) (h : Varies D r) :
    Full (column D (fun x => ((r x : ℂ)^2,(r x : ℂ)^1,(r x : ℂ)^0))) := by
  apply full_column k i
  · intro x hx
    have := cr x hx
    fun_prop
  intro p hz
  simp only [pair,pow_one,pow_zero,mul_one] at hz
  obtain ⟨x,hx,y,hy,z,hz',a,b,d⟩ := h
  exact quadratic p _ _ _ (by exact_mod_cast a) (by exact_mod_cast b)
    (by exact_mod_cast d) (hz x hx) (hz y hy) (hz z hz')

end Matheron.Fibre.Modes
