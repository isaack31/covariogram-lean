import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

open PowerSeries
namespace Matheron.Slice

variable {A : Type} [CommRing A] {k : ℕ}

/-- Only the constant coefficient of a multiplier contributes at the
first possible order of a difference of two transverse Taylor series. -/
theorem first_product (P D : PowerSeries A) (h : ∀ i < k, coeff i D = 0) :
    coeff k (P * D) = coeff 0 P * coeff k D := by
  rw [coeff_mul, Finset.sum_eq_single (0,k)]
  · rintro ⟨i,j⟩ hij ne
    have e : i+j = k := Finset.mem_antidiagonal.mp hij
    have nz : i ≠ 0 := by
      intro hi
      have hj : j = k := by omega
      exact ne (Prod.ext hi hj)
    change coeff i P * coeff j D = 0
    rw [h j (by omega), mul_zero]
  · simp

/-- At the first varying order, removing a common factor commutes
with taking the transverse coefficient, with multiplier F(0). -/
theorem first_transform (F J G R C : PowerSeries A) (quot : G = R * J)
    (h : ∀ i < k, coeff i R = coeff i C) :
    coeff k (F * G - C * (F * J)) = coeff 0 F * coeff k (G - C * J) ∧
    coeff k (G - C * J) = coeff 0 J * (coeff k R - coeff k C) := by
  have vanish (i : ℕ) (lt : i < k) : coeff i (R-C) = 0 := by
    rw [map_sub,h i lt,sub_self]
  have e : G - C * J = J * (R-C) := by rw [quot]; ring
  rw [show F * G - C * (F * J) = (F*J) * (R-C) by rw [quot]; ring, e,
    first_product _ _ vanish, first_product _ _ vanish, map_sub,
    coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply,
    ← coeff_zero_eq_constantCoeff_apply, mul_assoc]
  exact ⟨rfl,rfl⟩

/-- Compare the quotient identity at opposite arguments to the same
identity at the origin. L and D already include the change t ↦ -t. -/
theorem first_reflection (R L C D : PowerSeries A) (eq : R*L = C*D)
    (one : coeff 0 L = 1) (one' : coeff 0 C = 1)
    (left : ∀ i < k, coeff i R = coeff i C)
    (right : ∀ i < k, coeff i L = coeff i D) :
    (coeff k R - coeff k C) + (coeff k L - coeff k D) = 0 := by
  have zero : L*(R-C) + C*(L-D) = 0 := by
    calc
      _ = R*L - C*D := by ring
      _ = 0 := sub_eq_zero.mpr eq
  have h := congrArg (coeff k) zero
  rw [map_add, map_zero, first_product L _ (fun i hi => by rw [map_sub,left i hi,sub_self]),
     first_product C _ (fun i hi => by rw [map_sub,right i hi,sub_self]),one,one',
     one_mul,one_mul,map_sub,map_sub] at h
  exact h

end Matheron.Slice
