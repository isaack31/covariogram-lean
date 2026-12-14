import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter
open scoped Topology
namespace Matheron.Corner

/-- Error in one of the four corner products, after removal of the two
first-order terms. Here a,b are the two mean excesses, s,t the signed
coefficients of the first powers of a,b. -/
def error (p a b u v w s t : ℝ) : ℝ :=
  p*w - u*v*(1+a*s+b*t)

/-- Each odd term is multiplied by a difference of opposite marginals.
After averaging, the remaining error is relative to the product a*b,
even if the two scales shrink at different rates. -/
theorem paired_error {p a b u v x y w z r q f g h k δ : ℝ}
    (hu : p ≤ u) (hv : p ≤ v) (hx : p ≤ x) (hy : p ≤ y)
    (ha : u + v = 2*(p+a)) (hb : x + y = 2*(p+b))
    (hf : |u*f + v*g| ≤ 2*δ) (hg : |x*h + y*k| ≤ 2*δ)
    (e₁ : |error p a b u x w f h| ≤ a*b*δ)
    (e₂ : |error p a b u y z (-f) k| ≤ a*b*δ)
    (e₃ : |error p a b v x r g (-h)| ≤ a*b*δ)
    (e₄ : |error p a b v y q (-g) (-k)| ≤ a*b*δ) :
    |p*((w+z+r+q)/4-p-a-b)-a*b| ≤ 3*a*b*δ := by
  have a0 : 0 ≤ a := by linarith
  have b0 : 0 ≤ b := by linarith
  have x₁ : |a * ((u*f+v*g)*(x-y))| ≤ a * (2*δ*(2*b)) := by
    rw [abs_mul, abs_of_nonneg a0, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hf
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) ((abs_nonneg _).trans hf)) a0
  have x₂ : |b * ((x*h+y*k)*(u-v))| ≤ b * (2*δ*(2*a)) := by
    rw [abs_mul, abs_of_nonneg b0, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hg
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) ((abs_nonneg _).trans hg)) b0
  have prod := congrArg₂ (· * ·) ha hb
  simp only [abs_le, error] at e₁ e₂ e₃ e₄ x₁ x₂ ⊢
  constructor <;> linarith only [prod, e₁.1, e₁.2, e₂.1, e₂.2, e₃.1, e₃.2,
    e₄.1, e₄.2, x₁.1, x₁.2, x₂.1, x₂.2]

/-- Passing from the normalized mixed limit to a strict inequality
between mixed areas. The margin is positive for every proper split. -/
theorem mixed_gap {ι : Type*} {l : Filter ι} {p γ : ℝ}
    {a b u v m : ι → ℝ} (pos : 0 < γ) (lt : γ < 1)
    (ha : ∀ᶠ i in l, 0 < u i ∧ (2-γ)*u i ≤ a i)
    (hb : ∀ᶠ i in l, 0 < v i ∧ (1+γ)*v i ≤ b i)
    (lim : Tendsto (fun i => 2*p*m i/(a i*b i)) l (𝓝 1)) :
    ∀ᶠ i in l, (1+γ*(1-γ)/4)*u i*v i < p*m i := by
  have d : 0 < γ*(1-γ) := mul_pos pos (sub_pos.mpr lt)
  have cut : (2+γ*(1-γ)/2)/(2+γ*(1-γ)) < 1 := by
    rw [div_lt_iff₀ (by linarith : 0 < 2+γ*(1-γ))]
    linarith
  filter_upwards [ha, hb, lim.eventually (Ioi_mem_nhds cut)] with i hi hj h
  obtain ⟨hu, au⟩ := hi
  obtain ⟨hv, bv⟩ := hj
  have pu : 0 < (2-γ)*u i := mul_pos (by linarith) hu
  have pv : 0 < (1+γ)*v i := by positivity
  have ab := mul_le_mul au bv pv.le (pu.le.trans au)
  have eq : (2-γ)*u i*((1+γ)*v i) = (2+γ*(1-γ))*(u i*v i) := by ring
  rw [eq] at ab
  change _ < 2*p*m i/(a i*b i) at h
  rw [div_lt_div_iff₀ (by linarith : 0 < 2+γ*(1-γ))
    (mul_pos (pu.trans_le au) (pv.trans_le bv))] at h
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2+γ*(1-γ) by linarith)
  linarith only [h, mul_le_mul_of_nonneg_left ab (show 0 ≤ 2+γ*(1-γ)/2 by linarith)]

end Matheron.Corner
