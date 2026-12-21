import CommonRows

/-! A zero forces the two coefficient vectors to be proportional.
One nonzero Fourier sample determines the modulus of that ratio. -/
open Set Filter Metric
open scoped Topology unitInterval
noncomputable section
namespace Matheron.Contact

open scoped ComplexConjugate

/-- After multiplying both asymptotic rows by i and writing z = -wζ.
The signs of the vertical covectors are included in r and s. -/
def EndRows (ρ : ℂ) (p q r s a b : I → ℂ) : Prop :=
  CommonRows (fun u => p u * a u) (fun u => ρ * q u * conj (b u))
    (fun u => s u * b u) (fun u => ρ * r u * conj (a u))

variable {ρ : ℂ} {p q r s a b : I → ℂ}

theorem EndRows.leading (h : EndRows ρ p q r s a b) (p0 : p 0 ≠ 0) (a0 : a 0 ≠ 0) :
    (ρ ≠ 0 ∧ q 0 ≠ 0) ∧ b 0 ≠ 0 := by
  have v := mul_ne_zero p0 a0
  rw [(CommonRows.seed h).1] at v
  simpa only [ne_eq,mul_eq_zero,map_eq_zero,not_or] using v

theorem EndRows.det (h : EndRows ρ p q r s a b)
    (cp : Continuous p) (cq : Continuous q) (ca : Continuous a) (cb : Continuous b)
    (np : ∀ u, p u ≠ 0) (nq : ∀ u, q u ≠ 0)
    (na : ∀ u, a u ≠ 0) (nb : ∀ u, b u ≠ 0) (u : I) :
    p u * r u * (‖a u‖ : ℂ)^2 = q u * s u * (‖b u‖ : ℂ)^2 := by
  have nr := (h.leading (np 0) (na 0)).1.1
  have d := CommonRows.det h (cp.mul ca) ((continuous_const.mul cq).mul cb.star)
    (fun t => mul_ne_zero (np t) (na t))
    (fun t => mul_ne_zero (mul_ne_zero nr (nq t)) (by simpa using nb t)) u
  apply mul_left_cancel₀ nr
  rw [← Complex.mul_conj',← Complex.mul_conj']
  linear_combination d

theorem phase_match {A B C D z : ℂ} (det : A * D = B * C)
    (live : A + z * B ≠ 0) (plus : ‖A + z * B‖ = ‖C + z * D‖) : ‖A‖ = ‖C‖ := by
  have e : A * (C + z*D) = C * (A + z*B) := by linear_combination z * det
  have n := congrArg norm e
  rw [norm_mul,norm_mul,← plus] at n
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr live) n

theorem EndRows.phase (h : EndRows ρ p q r s a b)
    (cp : Continuous p) (cq : Continuous q) (ca : Continuous a) (cb : Continuous b)
    (np : ∀ u, p u ≠ 0) (nq : ∀ u, q u ≠ 0)
    (na : ∀ u, a u ≠ 0) (nb : ∀ u, b u ≠ 0) (u : I) {z : ℂ}
    (live : p u * a u + z * (q u * conj (b u)) ≠ 0)
    (plus : ‖p u * a u + z * (q u * conj (b u))‖ =
      ‖s u * b u + z * (r u * conj (a u))‖) :
    ‖p u * a u‖ = ‖s u * b u‖ := by
  have d := h.det cp cq ca cb np nq na nb u
  rw [← Complex.mul_conj',← Complex.mul_conj'] at d
  exact phase_match (by linear_combination d) live plus

end Matheron.Contact
