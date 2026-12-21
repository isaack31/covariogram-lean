import LeadingOrders
import HadamardSplit
import Mathlib.Topology.Compactness.Lindelof

open Polynomial Set Matheron.Liu
namespace Matheron.Edge

/-- Linewise common leading form. It suffices that the normalized rays
have zeros in one countable set. They need not be given with equal divisors. -/
theorem common_leading {S W : Set ℂ} (many : ¬ S.Countable) (count : W.Countable)
    (P : ℂ → ℂ[X]) (Q : ℂ → ℂ → ℂ) (d : ℕ)
    (deg : ∀ z, (P z).natDegree ≤ d)
    (nz : ∀ x ∈ S, (P 0).eval x ≠ 0)
    (ray : ∀ x ∈ S, Ray (Q x))
    (zeros : ∀ x ∈ S, ∀ w, Q x w = 0 → w ∈ W)
    (rep : ∀ x ∈ S, ∀ z, (P z).eval x = (P 0).eval x * Q x z) :
    ∃ F : ℂ → ℂ, F 0 = 1 ∧ ∀ z, P z = C (F z) * P 0 := by
  obtain ⟨T,sub,inf,orders⟩ := generic_orders many count P Q d deg nz
    (fun x hx w => (ray x hx).entire.analyticAt w) zeros rep
  obtain ⟨y,hy⟩ := inf.nonempty
  have ry := ray y (sub hy)
  refine leading_separation inf P (canonical (mult (Q y))) (fun x => deriv (Q x) 0)
    d deg (fun x hx => nz x (sub hx)) (canonical_zero _)
    ry.sums.entire.continuous.continuousAt ?_
  intro x hx z
  have rx := ray x (sub hx)
  have e : mult (Q x) = mult (Q y) := by
    funext w
    rw [rx.mult_eq,ry.mult_eq,orders x hx y hy w]
  rw [rep x (sub hx),rx.reconstruct z,e]
  ring

/-- Specialization to the common entire transform of the contact body.
Only zero inclusion is required from the limiting factorization. -/
theorem contact_leading {S : Set ℂ} (many : ¬ S.Countable)
    (P : ℂ → ℂ[X]) (Q : ℂ → ℂ → ℂ) (d : ℕ)
    (deg : ∀ z, (P z).natDegree ≤ d)
    (nz : ∀ x ∈ S, (P 0).eval x ≠ 0)
    (ray : ∀ x ∈ S, Ray (Q x))
    {Z : ℂ → ℂ} (ent : AnalyticOnNhd ℂ Z univ) (nonzero : Z 0 ≠ 0)
    (zeros : ∀ x ∈ S, ∀ w, Q x w = 0 → Z w = 0)
    (rep : ∀ x ∈ S, ∀ z, (P z).eval x = (P 0).eval x * Q x z) :
    ∃ F : ℂ → ℂ, Ray F ∧ ∀ z, P z = C (F z) * P 0 := by
  have count : {w | Z w = 0}.Countable := by
    rcases ent.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
    · exact (nonzero (h (mem_univ 0))).elim
    have hc : {w | Z w = 0}ᶜ ∈ Filter.codiscrete ℂ := h
    exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (compl_mem_codiscrete_iff.mp hc).2
  obtain ⟨F,_,e⟩ := common_leading many count P Q d deg nz ray zeros rep
  obtain ⟨x,hx⟩ := (show S.Infinite from fun h => many h.countable).nonempty
  have eq : Q x = F := by
    funext z
    have same := rep x hx z
    rw [e z,eval_mul,eval_C,mul_comm (F z)] at same
    exact mul_left_cancel₀ (nz x hx) same.symm
  exact ⟨F,eq ▸ ray x hx,e⟩

end Matheron.Edge
