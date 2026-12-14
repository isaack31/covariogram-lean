import GCDNumerator
import BoundedQuotient

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open Polynomial
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {x : W} {P Q : W → ℂ[X]} {m n j : ℕ}

theorem polyAt_monicOfCoeff (c : Fin j → W → ℂ) (h : ∀ i, AnalyticAt ℂ (c i) x) :
    PolyAt (fun y => Polynomial.monicOfCoeff (fun i => c i y)) x j := by
  refine polyAt_of_coeff (Eventually.of_forall fun _ =>
    ⟨Polynomial.monic_monicOfCoeff _, Polynomial.natDegree_monicOfCoeff _⟩) ?_
  intro i hi
  apply (h ⟨i,hi⟩).congr
  exact Eventually.of_forall fun y => (Polynomial.coeff_monicOfCoeff
    (fun t => c t y) ⟨i,hi⟩).symm

theorem PolyAt.dvd_frequent (h : PolyAt P x m) (q : PolyAt Q x n)
    (div : ∃ᶠ y in 𝓝 x, Q y ∣ P y) : Q x ∣ P x := by
  apply (modByMonic_eq_zero_iff_dvd q.fixed.self_of_nhds.1).mp
  ext i
  rw [coeff_zero]
  have c := (TauCeti.analyticAt_coeff_modByMonic (fun k _ => h.coeff k)
    (fun k _ => q.coeff k) (h.fixed.mono fun _ hy => hy.2.le) q.fixed i).continuousAt
  by_contra ne
  obtain ⟨y,d,fy,ny⟩ := (div.and_eventually (q.fixed.and (c.eventually_ne ne))).exists
  exact ny (by rw [(modByMonic_eq_zero_iff_dvd fy.1).mpr d, coeff_zero])

variable [FiniteDimensional ℂ W]

/-- At the generic degree each monic coefficient is a bounded quotient
of holomorphic minors. No hypothesis about simple roots is needed. -/
theorem PolyAt.lift_coeff (h : PolyAt P x m) (q : PolyAt Q x n) (hj : j ≤ min m n)
    (ne : ∃ᶠ y in 𝓝 x, (P y).psc (Q y) m n j ≠ 0)
    (deg : ∀ᶠ y in 𝓝 x, (P y).psc (Q y) m n j ≠ 0 →
      (EuclideanDomain.gcd (P y) (Q y)).natDegree = j) (i : ℕ) :
    ∃ a : W → ℂ, AnalyticAt ℂ a x ∧ ∀ᶠ y in 𝓝 x, (P y).psc (Q y) m n j ≠ 0 →
      a y = (monicGCD (P y) (Q y)).coeff i := by
  obtain ⟨f,an,e⟩ := h.numerator q hj i
  obtain ⟨B,hB⟩ := h.gcd_bound Q i j
  have E : ∀ᶠ y in 𝓝 x, (P y).psc (Q y) m n j ≠ 0 →
      f y / (P y).psc (Q y) m n j = (monicGCD (P y) (Q y)).coeff i := by
    filter_upwards [deg,e] with y dy ey ny
    rw [ey (dy ny),mul_div_cancel_left₀ _ ny]
  obtain ⟨a,aa,ea⟩ := extend_quotient an (h.psc q j) ne (B := B) (by
    filter_upwards [E,hB,deg] with y ey by' dy ny
    rw [ey ny]
    exact by' (dy ny))
  refine ⟨a,aa,?_⟩
  filter_upwards [E,ea] with y ey ay ny
  exact (ay ny).trans (ey ny)

/-- A holomorphic polynomial dividing P and Q, with equality to the
monic gcd off an analytic exceptional set. Its degree stays constant
across a jump of the pointwise gcd. -/
theorem PolyAt.common_divisor (h : PolyAt P x m) (q : PolyAt Q x n) :
    ∃ (j : ℕ) (D : W → ℂ[X]) (g : W → ℂ), PolyAt D x j ∧ AnalyticAt ℂ g x ∧
      (∃ᶠ y in 𝓝 x, g y ≠ 0) ∧ ∀ᶠ y in 𝓝 x,
        (D y ∣ P y ∧ D y ∣ Q y) ∧ (g y ≠ 0 → D y = monicGCD (P y) (Q y)) := by
  obtain ⟨j,hj,ne,deg⟩ := h.generic_degree q
  let g := fun y => (P y).psc (Q y) m n j
  choose c hc ec using fun i : Fin j => h.lift_coeff q hj ne deg i
  let D := fun y => Polynomial.monicOfCoeff (fun i => c i y)
  have a : PolyAt D x j := polyAt_monicOfCoeff c hc
  have eq : ∀ᶠ y in 𝓝 x, g y ≠ 0 → D y = monicGCD (P y) (Q y) := by
    filter_upwards [eventually_all.mpr ec,deg,h.fixed] with y ey dy hy ny
    have e : (fun i => c i y) = fun i : Fin j => (monicGCD (P y) (Q y)).coeff i :=
      funext fun i => ey i ny
    unfold D
    rw [e]
    exact Polynomial.monicOfCoeff_coeff (monicGCD_monic hy.1 _) (by
      rw [monicGCD,natDegree_normalize,dy ny])
  refine ⟨j,D,g,a,h.psc q j,ne,?_⟩
  filter_upwards [h.near,q.near,a.near,nonzero_near (h.psc q j) ne,
    eventually_eventually_nhds.mpr eq] with y hy qy ay ny ey
  refine ⟨?_,ey.self_of_nhds⟩
  have d : ∃ᶠ z in 𝓝 y, D z ∣ P z ∧ D z ∣ Q z := by
    refine (ny.and_eventually ey).mono fun z hz => ?_
    rw [hz.2 hz.1]
    exact ⟨monicGCD_dvd _ _,normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)⟩
  exact ⟨hy.dvd_frequent ay (d.mono fun _ e => e.1),
    qy.dvd_frequent ay (d.mono fun _ e => e.2)⟩

end Matheron.Liu
