import ContactRates

/-! The two iterated contact limits give a normalized product on
each transverse complex line. The normalization removes the two
horizontal masses and keeps the translation in the exponent. -/
open Set MeasureTheory Filter Polynomial Matheron.Contact Matheron.Liu
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {K : Set E} {a b : BaseContact K} {P Q : ℂ → ℂ[X]}
    {f g : V → ℂ} {p q : E} {w : V} {d l : ℕ}

def successive : Filter (ℝ × ℝ) := (atTop : Filter ℝ).curry atTop

def doubleRatio (K : Set E) (i j : V) (x : E) (v : V) (t : ℝ × ℝ) :=
  let m := (t.1:ℂ) • i
  let n := (t.2:ℂ) • j
  exponentialTransform K (m+v+n) * Complex.exp (-(v x)) / exponentialTransform K (m+n)

private theorem successive_limit {G : ℝ × ℝ → ℂ} {H : ℝ → ℂ} {c : ℂ}
    (inner : ∀ᶠ t : ℝ in atTop, Tendsto (fun s => G (t,s)) atTop (𝓝 (H t)))
    (outer : Tendsto H atTop (𝓝 c)) : Tendsto G successive (𝓝 c) := by
  intro U hU
  obtain ⟨W,sub,op,hc⟩ := mem_nhds_iff.mp hU
  change ∀ᶠ t : ℝ in atTop, ∀ᶠ s : ℝ in atTop, G (t,s) ∈ U
  exact (inner.and (outer.eventually (op.mem_nhds hc))).mono fun _ h =>
    h.1 (mem_of_superset (op.mem_nhds h.2) sub)

private theorem normalize {x y k e : ℂ} (nz : k ≠ 0) :
    x / k * e / (y / k) = x * e / y := by
  rw [div_mul_eq_mul_div,div_div_div_cancel_right₀ nz]

/-- Divide the paired limit by its value at zero before identifying
the limiting transform. No nonvanishing away from zero is required. -/
theorem successive_product (hK : Body K)
    (row : TiltRow K f g p q b.axis a.axis d l w (fibreRatio K a.frame a.x) P)
    (other : TiltRow K g f q p a.axis b.axis l d w (fibreRatio K b.frame b.x) Q)
    (ag : Along (recentered g q) a.axis l)
    (np : (P 0).coeff d ≠ 0) (nq : (Q 0).coeff l ≠ 0) (z : ℂ) :
    Tendsto (doubleRatio K b.axis a.axis (p+q) (z • w)) successive
      (𝓝 ((P z).coeff d * (Q z).coeff l / ((P 0).coeff d * (Q 0).coeff l))) := by
  have zero := row.paired_limit other ag 0
  simp only [show (0:ℂ) • w = 0 from zero_smul ℂ w,add_zero,zero_apply,neg_zero,
    Complex.exp_zero,mul_one] at zero
  have nz (c : BaseContact K) (s : ℝ) : exponentialTransform K ((s:ℂ) • c.axis) ≠ 0 := by
    obtain ⟨u,eu⟩ := baseAxis_real c.frame c.dir
    rw [BaseContact.axis,eu,axis_scale,real_normalizer]
    exact Complex.ofReal_ne_zero.mpr (hK.laplace_pos _).ne'
  apply successive_limit _ ((row.paired_limit other ag z).div zero (mul_ne_zero np nq))
  filter_upwards [zero.eventually (eventually_ne_nhds (mul_ne_zero np nq))] with t ht
  let m := (t:ℂ) • b.axis
  let v := z • w
  have ne : fibreRatio K a.frame a.x m ≠ 0 := by
    intro bad
    exact ht (by rw [show fibreRatio K a.frame a.x ((t:ℂ) • b.axis) = 0 from bad,zero_div])
  have lim := ((a.contact_limit hK (m+v)).mul_const (Complex.exp (-(v (p+q))))).div
    (a.contact_limit hK m) ne
  rw [Pi.div_apply,div_div_div_cancel_right₀ (nz b t)]
  exact lim.congr (fun s => normalize (nz a s))

end Matheron.Boundary
