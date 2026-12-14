import EdgePole
import ChordVolume

open Filter Polynomial MeasureTheory Set
open scoped Topology NNReal
namespace Matheron.Edge

variable {P Q : ℕ → ℂ[X]} {F G U V : ℕ → ℂ → ℂ}
    {M : ℂ → ℂ} {R : ℝ≥0}
    (hp : ∀ j, P j ≠ 0) (hq : ∀ j, Q j ≠ 0)
    (deg : ∀ j, (P j).natDegree = (Q j).natDegree)
    (bound : ∀ j, (Q j).cauchyBound ≤ R)
    (varies : ∀ j, ∃ x y : ℂ, (P j).eval x * (Q j).eval y ≠ (P j).eval y * (Q j).eval x)
    (cont : ∀ j, Continuous (F j) ∧ Continuous (G j) ∧ Continuous (U j) ∧ Continuous (V j))
    (eq : ∀ j t, (Q j).eval t * F j t = (P j).eval t * G j t)
    (rev : ∀ j t, (Q j).eval t * U j t = (P j).eval t * V j t)
    (left : ∀ z, Tendsto (Function.uncurry G) (atTop ×ˢ 𝓝 z) (𝓝 (M z)))
    (opp : ∀ z, Tendsto (Function.uncurry V) (atTop ×ˢ 𝓝 z) (𝓝 (M (-z))))

include hp hq deg bound varies cont eq rev left opp

/-- Two sequences of transform identities, the second read at the
opposite arguments, give opposite zeros for the same limiting function.
A uniform Cauchy bound concerns the original denominators, with no
assumption on cancellation or on multiplicities in the limit. -/
theorem opposite_zeros :
    ∃ c : ℂ, c.re ≤ 0 ∧ M c = 0 ∧ M (-c) = 0 := by
  choose z hz kill using fun j => pole_forces_zero (hp j) (hq j) (deg j) (varies j)
  have bounded (j : ℕ) : z j ∈ Metric.closedBall (0 : ℂ) (R : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (show ‖z j‖₊ ≤ R from ((hz j).norm_lt_cauchyBound (hq j)).le.trans (bound j))
  obtain ⟨c,_,φ,inc,lim⟩ :=
    (isCompact_closedBall (0 : ℂ) (R : ℝ)).tendsto_subseq bounded
  have paired : Tendsto (fun j => (φ j, z (φ j))) atTop (atTop ×ˢ 𝓝 c) :=
    inc.tendsto_atTop.prodMk lim
  have first : M c = 0 := by
    apply tendsto_nhds_unique ((left c).comp paired)
    apply tendsto_const_nhds.congr
    intro i
    obtain ⟨cf,cg,_⟩ := cont (φ i)
    exact (kill _ _ _ cf cg (eq _)).symm
  have second : M (-c) = 0 := by
    apply tendsto_nhds_unique ((opp c).comp paired)
    apply tendsto_const_nhds.congr
    intro i
    obtain ⟨_,_,cu,cv⟩ := cont (φ i)
    exact (kill _ _ _ cu cv (rev _)).symm
  rcases le_total c.re 0 with h | h
  · exact ⟨c,h,first,second⟩
  · exact ⟨-c,by simpa using h,second,by simpa using first⟩

/-- The numerical test from the two families of jump identities.
The analytic inputs are separated from the polynomial and measure
arguments: a uniform root bound, continuity and the two limits,
the representation of the projected transform, and accumulation. -/
theorem obstruction {ν : Measure ℝ} [IsFiniteMeasure ν] {A d : ℝ} {w : ℝ → ℝ}
    (rep : ∀ z, (M z).re = A + ∫ s : ℝ, (Complex.exp (z * s)).re ∂ν)
    (right : ∀ᵐ s ∂ν, 0 ≤ s)
    (acc : ∀ r : ℝ, 0 < r → 0 < ν (Ioo 0 r))
    (hd : 0 < d) (nn : ∀ t ∈ Icc (-d) d, 0 ≤ w t)
    (conc : ConcaveOn ℝ (Icc (-d) d) w)
    (jump : Tendsto (fun h => (2*w 0^5 - w (-h)^5 - w h^5) / h) (𝓝[>] 0)
      (𝓝 (A + ν.real univ))) :
    2*A*d < 5*w 0^4 * (2*w 0 - w (-d) - w d) := by
  obtain ⟨c,hc,h,_⟩ := opposite_zeros hp hq deg bound varies cont eq rev left opp
  apply three_sections hd nn conc jump right acc hc
  rw [← rep, h, Complex.zero_re]

end Matheron.Edge
