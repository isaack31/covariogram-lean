import WindowEnergy
import LengthGrowth

/-! The whole-line obstruction for polynomially growing cuts.
The profiles themselves need not be square integrable. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
open MeasureTheory
open scoped ENNReal

/-- Sufficient quantitative data on finite truncations. The radii are
in Fourier coordinates ξ, where the phase parameter is −2πξ. -/
structure WindowData (A B : ℝ → ℂ) (a : ℝ) where
  φ : ℝ → ℝ
  J : ℕ → Set ℝ
  R : ℕ → ℝ
  e : ℕ → ℝ
  measurable : Measurable φ
  sets : ∀ n, MeasurableSet (J n)
  finite : ∀ n, volume (J n) ≠ ⊤
  nested : Monotone J
  live : ∃ n, 0 < volume.real (J n)
  growth : ∃ (C : ℝ) (k : ℕ), ∀ᶠ n in atTop, volume.real (J n) ≤ C * (n:ℝ)^k
  small : Tendsto (fun n => e n ^ 2 * R n) atTop (𝓝 0)
  estimates : ∀ᶠ n in atTop, Window.Estimates (J n) (J (n+1)) φ a (R n) (e n) A B

theorem WindowData.oscillation {A B : ℝ → ℂ} {a : ℝ} (w : WindowData A B a)
    (ha : 0 < a) (hlt : a < 1) : ¬ ∀ t, ‖A t‖ = ‖B t‖ := by
  intro eq
  obtain ⟨p,hp,pa⟩ := exists_between ((one_lt_div ha).mpr hlt)
  obtain ⟨N,hN⟩ := w.live
  obtain ⟨C,k,hC⟩ := w.growth
  have hc := Window.one_le_cost hp
  have v := add_pos (mul_pos (zero_lt_one.trans hp) ha) (zero_lt_one.trans_le hc)
  have gap : p * a + Window.cost p < 1 + Window.cost p :=
    by linarith only [(lt_div_iff₀ ha).mp pa]
  refine length_growth_obstruction (W := fun n => volume.real (w.J n)) (e := fun n => 8 * Window.cost p * Real.pi *
    (w.e n ^ 2 * w.R n)) v gap hN ?_ hC ?_ ?_
  · filter_upwards [eventually_ge_atTop N] with n hn
    exact measureReal_mono (w.nested hn) (w.finite _)
  · filter_upwards [w.estimates] with n hn
    exact Window.step w.measurable ha hp (w.sets n) (w.sets _) (w.finite _)
      (w.nested (Nat.le_succ n)) hn eq
  · simpa using w.small.const_mul (8 * Window.cost p * Real.pi)

end Matheron.Contact
