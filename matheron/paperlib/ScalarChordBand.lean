import ChordAsymptotics

/-! Uniform separation from zero for the actual scalar chord transforms
at good scales, on closed subsets away from the imaginary axis. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

open Matheron.Surface Filter
open scoped Topology

theorem scalar_chord_band {K : Set E} (hK : Body K) {B V a b γ : ℝ}
    (pB : 0 < B) (hv : 2 ≤ V) (pa : 0 < a) (pb : 0 < b) (pγ : 0 < γ)
    (gap : 4*(1+b) < V*((1/8)*min (1/B) a)) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ n : E, ‖n‖ = 1 →
      GoodScale (surface (body hK)) B V n s →
      ∀ r l : ℝ, 0 < r → r*l = Real.exp (-s) →
        (surface (body hK)).real (ball n r) ≤ l →
        l ≤ (surface (body hK)).real (closedBall n r) →
      ∀ h : ℝ, a*Real.exp (-s) ≤ h → h ≤ b*Real.exp (-s) →
      ∀ z : ℂ, γ ≤ z.re → ‖z‖ ≤ 1 →
        ((1/8)*min (1/B) a/V^8 - (1/V^9)*(4*(1+b)))^2 * ‖z‖^2 ≤
          128*(4*(1+b))*‖normalizedLaplace (rescaledChord K n h l) z‖ := by
  by_contra! no
  choose s big n hn good r l pr scale left right h lo hi z real unit bad using
    fun i : ℕ => no (i:ℝ)
  have late : Tendsto s atTop atTop :=
    tendsto_atTop_mono big tendsto_natCast_atTop_atTop
  have inside (i : ℕ) : z i ∈ closedBall (0:ℂ) 1 := by simpa using unit i
  obtain ⟨w,hw,φ,mono,freq⟩ := (isCompact_closedBall (0:ℂ) 1).tendsto_subseq inside
  obtain ⟨ψ,P,str,_,conv,bound⟩ :=
    chord_asymptotics hK pB hv pa pb gap (n ∘ φ) (s ∘ φ) (r ∘ φ) (l ∘ φ) (h ∘ φ)
      (late.comp mono.tendsto_atTop) (fun i => hn _) (fun i => good _)
      (fun i => ⟨pr _,scale _,left _,right _⟩) (fun i => lo _) (fun i => hi _)
  have pw : γ ≤ w.re := ge_of_tendsto
    (Complex.continuous_re.continuousAt.tendsto.comp freq)
    (Eventually.of_forall fun i => real (φ i))
  have sw : ‖w‖ ≤ 1 := by simpa using hw
  let D := (1/8)*min (1/B) a/V^8 - (1/V^9)*(4*(1+b))
  have pos : 0 < D := CurvatureProfile.bend_gap hv gap
  have strict := pγ.trans_le pw
  have lower : D^2 * ‖w‖^2 ≤ 64*(4*(1+b))*‖P.transform w‖ := (bound w strict.le sw).2
  have fail : 128*(4*(1+b))*‖P.transform w‖ ≤ D^2 * ‖w‖^2 := by
    have wz := freq.comp str.tendsto_atTop
    apply le_of_tendsto_of_tendsto ((conv _ w wz strict).norm.const_mul _)
      ((wz.norm.pow 2).const_mul (D^2))
    exact Eventually.of_forall fun i => (bad (φ (ψ i))).le
  have pw' := strict.trans_le ((le_abs_self _).trans w.abs_re_le_norm)
  linarith only [lower,fail,mul_pos (pow_pos pos 2) (pow_pos pw' 2)]

end Matheron.Contact
