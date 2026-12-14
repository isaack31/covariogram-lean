import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

namespace Matheron.Contact

variable {ι : Type*} {l : Filter ι}

/-- The two normalized transforms concentrate at the same endpoint.
No lower bound is required on the ratio of their real Laplace masses. -/
theorem phase_pos {a b : ι → ℂ} {A B : ι → ℝ} {e : ℂ}
    (ha : Tendsto (fun t => a t / (A t : ℂ)) l (𝓝 e))
    (hb : Tendsto (fun t => b t / (B t : ℂ)) l (𝓝 e))
    (he : e ≠ 0) (hA : ∀ᶠ t in l, 0 < A t) (hB : ∀ᶠ t in l, 0 < B t) :
    ∀ᶠ t in l, 0 < (a t / b t).re := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp (ha.div hb he)
  rw [div_self he, Complex.one_re] at h
  filter_upwards [h.eventually (lt_mem_nhds zero_lt_one), hA, hB] with t hp pa pb
  change 0 < (a t / (A t : ℂ) / (b t / (B t : ℂ))).re at hp
  have e' : a t / (A t : ℂ) / (b t / (B t : ℂ)) =
      (↑(B t / A t) : ℂ) * (a t / b t) := by
    rw [Complex.ofReal_div]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rw [e', Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re] at hp
  exact pos_of_mul_pos_right hp (div_pos pb pa).le

/-- Two such ratios cannot cancel, even if the limiting phases at
the two ends differ from each other. -/
theorem no_opposite [l.NeBot] {a b c d : ι → ℂ} {A B C D : ι → ℝ} {e f : ℂ}
    (ha : Tendsto (fun t => a t / (A t : ℂ)) l (𝓝 e))
    (hb : Tendsto (fun t => b t / (B t : ℂ)) l (𝓝 e))
    (hc : Tendsto (fun t => c t / (C t : ℂ)) l (𝓝 f))
    (hd : Tendsto (fun t => d t / (D t : ℂ)) l (𝓝 f))
    (he : e ≠ 0) (hf : f ≠ 0)
    (hA : ∀ᶠ t in l, 0 < A t) (hB : ∀ᶠ t in l, 0 < B t)
    (hC : ∀ᶠ t in l, 0 < C t) (hD : ∀ᶠ t in l, 0 < D t)
    (cancel : ∀ᶠ t in l, a t / b t + c t / d t = 0) : False := by
  obtain ⟨t, h, k, z⟩ :=
    ((phase_pos ha hb he hA hB).and ((phase_pos hc hd hf hC hD).and cancel)).exists
  have eq := congrArg Complex.re z
  rw [Complex.add_re, Complex.zero_re] at eq
  exact (add_pos h k).ne' eq

end Matheron.Contact
