import ScaleNormalization
import LaplaceConvergence
import AbelChords

/-! Compactness for actual normalized chord transforms on the open
right half-plane. On the imaginary axis only the limiting profile
is evaluated, by Abel limits. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

open Matheron.Surface Filter
open scoped Topology

theorem chord_asymptotics {K : Set E} (hK : Body K) {B V a b : ℝ}
    (pB : 0 < B) (hv : 2 ≤ V) (pa : 0 < a) (pb : 0 < b)
    (gap : 4*(1+b) < V*((1/8)*min (1/B) a))
    (n : ℕ → E) (s r l h : ℕ → ℝ) (big : Tendsto s atTop atTop)
    (hn : ∀ i, ‖n i‖ = 1) (good : ∀ i, GoodScale (surface (body hK)) B V (n i) (s i))
    (sc : ∀ i, 0 < r i ∧ r i*l i = Real.exp (-s i) ∧
      (surface (body hK)).real (ball (n i) (r i)) ≤ l i ∧
      l i ≤ (surface (body hK)).real (closedBall (n i) (r i)))
    (lo : ∀ i, a*Real.exp (-s i) ≤ h i) (hi : ∀ i, h i ≤ b*Real.exp (-s i)) :
    ∃ (φ : ℕ → ℕ) (P : CurvatureProfile), StrictMono φ ∧
      (∀ u > 0, Tendsto (fun i => rescaledChord K (n (φ i)) (h (φ i)) (l (φ i)) u)
        atTop (𝓝 (P.height u))) ∧
      (∀ (w : ℕ → ℂ) (z : ℂ), Tendsto w atTop (𝓝 z) → 0 < z.re →
        Tendsto (fun i => normalizedLaplace
          (rescaledChord K (n (φ i)) (h (φ i)) (l (φ i))) (w i)) atTop (𝓝 (P.transform z))) ∧
      ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ 1 →
        Tendsto (fun ε : ℝ => normalizedLaplace P.height (z+ε)) (𝓝[>] 0) (𝓝 (P.transform z)) ∧
        ((1/8)*min (1/B) a/V^8 - (1/V^9)*(4*(1+b)))^2 * ‖z‖^2 ≤
          64*(4*(1+b))*‖P.transform z‖ := by
  obtain ⟨_,s₀,_,win⟩ := good_chord_profile hK pB hv pa pb gap
  obtain ⟨N,late⟩ := eventually_atTop.1 (big.eventually (eventually_ge_atTop s₀))
  let ψ := fun i : ℕ => i+N
  have mono : StrictMono ψ := fun _ _ h => Nat.add_lt_add_right h N
  obtain ⟨R,J,φ,P,str,sf,test,lim,_,_,bound⟩ := win (n ∘ ψ) (s ∘ ψ) (h ∘ ψ)
    (big.comp mono.tendsto_atTop) (fun i => hn _) (fun i => late (ψ i) (Nat.le_add_left _ _))
    (fun i => good _) (fun i => lo _) (fun i => hi _)
  have id (i : ℕ) : J i = l (ψ i) := by
    obtain ⟨p,_,e,m,v⟩ := test i
    obtain ⟨p',e',m',v'⟩ := sc (ψ i)
    exact (scale_unique p e m v p' e' m' v').2
  let τ := ψ ∘ φ
  let F (i : ℕ) := rescaledChord K (n (τ i)) (h (τ i)) (l (τ i))
  have conv (u : ℝ) (pu : 0 < u) : Tendsto (fun i => F i u) atTop (𝓝 (P.height u)) := by
    simpa only [F,τ,Function.comp_apply,id] using (lim u pu).2
  refine ⟨τ,P,mono.comp str,conv,?_,fun z hz sm => ⟨P.abel hz sm,bound z hz sm⟩⟩
  intro w z freq hr
  rw [← (P.laplace_eq hr).2]
  obtain ⟨C,pC,up⟩ := balanced_growth hK pB pb
  have meas (i : ℕ) : Measurable (F i) :=
    ((chord_semicontinuous hK.compact (n (τ i))).measurable.comp
      (measurable_const.mul measurable_id)).div_const _
  refine laplace_convergence pC meas (fun i => ?_) conv freq hr
  obtain ⟨pr,scale,m,v⟩ := sc (τ i)
  have pl := pos_of_mul_pos_right ((Real.exp_pos _).trans_eq scale.symm) pr.le
  exact up (hn _) (good _) pr pl scale m v ((mul_pos pa (Real.exp_pos _)).trans_le (lo _)) (hi _)

end Matheron.Contact
