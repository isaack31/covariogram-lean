import MomentSeries
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open Finset FormalMultilinearSeries
noncomputable section
namespace Matheron.Moments

/-- Scalar power series grouped by total degree. -/
def Expands (a : Seq) (F : ℂ → ℂ) := ∀ t : ℂ, HasSum (fun n => a n * t^n) (F t)

variable {a b : Seq} {F G : ℂ → ℂ}

theorem Expands.mul (h : Expands a F) (l : Expands b G) :
    Expands (conv a b) (fun t => F t * G t) := by
  intro t
  have x := summable_norm_iff.mpr (h t).summable
  have y := summable_norm_iff.mpr (l t).summable
  have p := (summable_norm_sum_mul_antidiagonal_of_summable_norm x y).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm x y,
    (h t).tsum_eq,(l t).tsum_eq] at p
  refine p.congr_fun fun n => ?_
  rw [conv,sum_mul]
  refine sum_congr rfl fun ij hij => ?_
  rw [← mem_antidiagonal.mp hij,pow_add]
  ring

private theorem Expands.series (h : Expands a F) :
    HasFPowerSeriesAt F (ofScalars ℂ a) 0 := by
  have l := summable_norm_iff.mpr (h 1).summable
  refine ⟨1,?_,zero_lt_one,?_⟩
  · have u := (ofScalars ℂ a).le_radius_of_summable_norm (r := 1) (by
      simpa only [ofScalars_norm,NNReal.coe_one,one_pow,mul_one] using l)
    simpa using u
  · intro y _
    simpa only [zero_add,ofScalars_apply_eq,smul_eq_mul] using h y

theorem Expands.unique (h : Expands a F) (l : Expands b G) (eq : ∀ t, F t = G t) :
    a = b := by
  obtain rfl := funext eq
  exact ofScalars_series_injective ℂ ℂ (h.series.eq_formalMultilinearSeries l.series)

theorem Expands.reverse {k : Kernel} (hk : EvenKernel k) (h : Expands (mix k a b) F) :
    Expands (mix k a b) (fun t => F (-t)) := by
  intro t
  refine (h (-t)).congr_fun fun n => ?_
  by_cases hn : n % 2 = 0
  · rw [(Nat.even_iff.mpr hn).neg_pow]
  · have z : mix k a b n = 0 := by
      apply sum_eq_zero
      intro p hp
      have u : p.1 + p.2 = n := mem_antidiagonal.mp hp
      rw [hk.2 _ _ (by omega),zero_mul,zero_mul]
    rw [z,zero_mul,zero_mul]

end Matheron.Moments
