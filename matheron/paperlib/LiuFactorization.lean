import DiscPolynomial
import PolynomialChart

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open Polynomial

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
local notation "V" => E →L[ℝ] ℂ

/-- Local polynomial models of the common zeros of the two actual
Fourier–Laplace transforms, including arbitrarily ramified fibres. -/
theorem local_common_models (hK : Body K) (hL : Body L) : LocalCommonModels K L := by
  intro x R hr
  let : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  obtain ⟨m,P,p,pe⟩ := ray_polynomial hK x R
  obtain ⟨n,Q,q,qe⟩ := ray_polynomial hL x R
  obtain ⟨j,D,g,d,ag,ng,dg⟩ := p.common_divisor q
  let μ := fun y a => (D y).roots.count a
  have le : ∀ᶠ y in 𝓝 x, ∀ a : ℂ, ‖a‖ ≤ R → μ y a ≤ mult (ray K y) a := by
    filter_upwards [dg,pe,p.fixed] with y dy py hy a ha
    rw [← py a ha]
    exact Multiset.count_le_of_le a (Polynomial.roots.le_of_dvd hy.1.ne_zero dy.1.1)
  have good : ∀ᶠ y in 𝓝 x, g y ≠ 0 → ∀ a : ℂ, ‖a‖ ≤ R →
      μ y a = common (ray K y) (ray L y) a := by
    filter_upwards [dg,pe,qe,p.fixed,q.fixed] with y dy py qy hy ly ny a ha
    unfold μ common
    rw [dy.2 ny,monicGCD,roots_normalize,roots_gcd _ _ hy.1.ne_zero ly.1.ne_zero,
      Multiset.count_inter,py a ha,qy a ha]
  refine ⟨μ,?_⟩
  filter_upwards [d.near,le,ag.eventually_analyticAt,nonzero_near ag ng,
    eventually_eventually_nhds.mpr good] with y dy ly ay ny gy
  have zero := ly 0 (by simpa using hr.le)
  rw [(ray_valid hK y).mult_eq, analyticOrderAt_eq_zero.mpr
    (Or.inr (by rw [ray_zero hK]; norm_num))] at zero
  have free : 0 ∉ (D y).roots := Multiset.count_eq_zero.mp (Nat.eq_zero_of_le_zero zero)
  exact ⟨dy.chart free R,ly,g,ay,ny,gy⟩

theorem regular_moments (hK : Body K) (hL : Body L) : RegularMoments K L :=
  (local_common_models hK hL).glue.regular hK hL

/-- Liu, Lu, Sun and Yang, Lemma 3.1(i), equation (3.1), in Laplace
coordinates. There is no auxiliary assumption on the common divisor. -/
theorem factorization (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) : ∃ A B, Factorization K L A B :=
  (local_common_models hK hL).factorization hK hL eq

end Matheron.Liu
