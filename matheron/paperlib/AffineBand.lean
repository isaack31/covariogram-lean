import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact integration on a single affine band. A collapsed band has
zero integral, even when its endpoint levels are only formal. -/
open Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Jumps

open Set MeasureTheory

def phase (c : ℂ) (q x r : ℝ) : ℂ := Complex.exp (c * ((q*x-r : ℝ) : ℂ))

theorem affine_band (c : ℂ) {q x y r L θ : ℝ} {ψ : ℝ → ℝ}
    (hl : 0 ≤ L) (ht : 0 ≤ θ) (hy : y = x + L*θ) (hd : 1-q*θ ≠ 0)
    (hψ : 0 < θ → ∀ s ∈ Icc 0 L, ψ (x + s*θ) = r+s) :
    IntervalIntegrable (fun u => c * phase c q u (ψ u)) volume x y ∧
    (∫ u in x..y, c * phase c q u (ψ u)) =
      ((θ/(1-q*θ) : ℝ) : ℂ) * (phase c q x r - phase c q y (r+L)) := by
  rcases ht.eq_or_lt with h|h
  · subst θ
    simp [hy, IntervalIntegrable.refl]
  let p (u : ℝ) := r + (u-x)/θ
  let E (u : ℝ) := phase c q u (p u)
  let k := θ/(1-q*θ)
  have hk : -k * (q-1/θ) = 1 := by
    unfold k
    rw [← neg_div, div_mul_eq_mul_div, div_eq_iff hd, mul_sub,
      mul_one_div, neg_div, div_self h.ne']
    ring
  have hp : EqOn ψ p (uIcc x y) := by
    rw [uIcc_of_le (by rw [hy]; exact le_add_of_nonneg_right (mul_nonneg hl h.le))]
    intro u hu
    have H := hψ h ((u-x)/θ) ⟨div_nonneg (sub_nonneg.mpr hu.1) h.le,
      (div_le_iff₀ h).mpr (by linarith [hu.2])⟩
    rw [div_mul_cancel₀ _ h.ne', show x+(u-x)=u by ring] at H
    exact H
  have der (u : ℝ) : HasDerivAt (fun v => -(k:ℂ)*E v) (c*E u) u := by
    have D : HasDerivAt (fun v => q*v-p v) (q-1/θ) u := by
      simpa only [p,mul_one] using! ((hasDerivAt_id' u).const_mul q).sub
        ((((hasDerivAt_id' u).sub_const x).div_const θ).const_add r)
    apply ((D.ofReal_comp.const_mul c).cexp.const_mul (-(k:ℂ))).congr_deriv
    change -(k:ℂ) * (E u * (c * ((q-1/θ : ℝ) : ℂ))) = c * E u
    calc
      _ = ((-k*(q-1/θ) : ℝ) : ℂ) * (c*E u) := by
        rw [Complex.ofReal_mul,Complex.ofReal_neg]; ring
      _ = _ := by rw [hk,Complex.ofReal_one,one_mul]
  have co : Continuous (fun u => c*E u) := by unfold E phase p; fun_prop
  refine ⟨IntervalIntegrable.congr (f := fun u => c * E u) ?_ (co.intervalIntegrable _ _), ?_⟩
  · intro u hu
    change c * E u = c * phase c q u (ψ u)
    rw [hp (uIoc_subset_uIcc hu)]
  calc
    _ = ∫ u in x..y, c*E u := intervalIntegral.integral_congr
      (fun u hu => congrArg (fun w => c * phase c q u w) (hp hu))
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => der u)
        (co.intervalIntegrable _ _)]
      have px : p x = r := by simp [p]
      have py : p y = r+L := by simp [p,hy,mul_div_cancel_right₀ _ h.ne']
      unfold E
      rw [px,py]
      unfold k
      ring

end Matheron.Contact.Jumps
