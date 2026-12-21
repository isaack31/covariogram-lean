import ChordRepresentation
import PlanarLimits
import ScaleWindows

/-! From the surface area measure and its good scales to a limit
profile and a quantitative bound throughout the closed half disk. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

open Matheron.Surface Filter
open scoped Topology

theorem good_chord_profile {K : Set E} (hK : Body K) {B V a b : ℝ}
    (pB : 0 < B) (hv : 2 ≤ V) (pa : 0 < a) (pb : 0 < b)
    (gap : 4*(1+b) < V*((1/8)*min (1/B) a)) :
    ∃ C s₀ : ℝ, 0 < C ∧ ∀ (n : ℕ → E) (s h : ℕ → ℝ), Tendsto s atTop atTop →
      (∀ i, ‖n i‖ = 1) → (∀ i, s₀ ≤ s i) →
      (∀ i, GoodScale (surface (body hK)) B V (n i) (s i)) →
      (∀ i, a*Real.exp (-s i) ≤ h i) → (∀ i, h i ≤ b*Real.exp (-s i)) →
      ∃ (r l : ℕ → ℝ) (φ : ℕ → ℕ) (P : CurvatureProfile),
        StrictMono φ ∧ SFinite P.κ ∧
        (∀ i, 0 < r i ∧ 0 < l i ∧ r i*l i = Real.exp (-s i) ∧
          (surface (body hK)).real (ball (n i) (r i)) ≤ l i ∧
          l i ≤ (surface (body hK)).real (closedBall (n i) (r i))) ∧
        (∀ u : ℝ, 0 < u → P.height u ≤ chordEnvelope C u ∧
          Tendsto (fun i => rescaledChord K (n (φ i)) (h (φ i)) (l (φ i)) u)
            atTop (𝓝 (P.height u))) ∧
        P.height 1 ≤ 4*(1+b) ∧ (1/8)*min (1/B) a/V^8 ≤ P.height (1/V^9) ∧
        ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ 1 →
          ((1/8)*min (1/B) a/V^8 - (1/V^9)*(4*(1+b)))^2 * ‖z‖^2 ≤
            64*(4*(1+b))*‖P.transform z‖ := by
  obtain ⟨C,s₀,pC,win⟩ := chord_window hK pB hv pa pb
  refine ⟨C,s₀,pC,fun n s h big hn late good lo hi => ?_⟩
  choose r l pr pl eq left right bounds using fun i => win (n i) (hn i) (s i) (late i) (good i)
  have ph (i : ℕ) := (mul_pos pa (Real.exp_pos _)).trans_le (lo i)
  have zero : Tendsto h atTop (𝓝 0) := by
    have upper : Tendsto (fun i => b*Real.exp (-s i)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp big).const_mul b
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper (fun i => (ph i).le) hi
  have est (i : ℕ) := bounds i (h i) (lo i) (hi i)
  obtain ⟨φ,L,mono,cc,inc,top,bot,lim⟩ :=
    extract_chords hK n h l hv hn ph pl zero (fun i => (est i).1) (fun i => (est i).2.1)
      (fun i => (est i).2.2)
  obtain ⟨P,sf,repr⟩ := represent_profile cc inc (fun u hu => (lim u hu).1.1)
  have pv : 0 < V := by linarith
  rw [← repr 1 zero_lt_one] at top
  rw [← repr (1/V^9) (by positivity)] at bot
  refine ⟨r,l,φ,P,mono,sf,fun i => ⟨pr i,pl i,eq i,left i,right i⟩,?_,top,bot,
    fun _ hr unit => P.two_heights hv gap top bot hr unit⟩
  intro u pu
  rw [repr u pu]
  exact ⟨(lim u pu).1.2,(lim u pu).2⟩

end Matheron.Contact
