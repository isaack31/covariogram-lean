import ExtractSides
import ScaleNormalization

/-! Recover the graph and its strict bend from the surface-area scale
hypotheses, with no bound on the limiting width imposed during extraction. -/
open Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron.Contact
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
open Matheron.Surface

/-- Changing the shear by a bounded amount adds a negligible term to
each rescaled endpoint at every fixed depth. -/
theorem shear_error {h l q : ℕ → ℝ} (ratio : Tendsto (fun i => h i / l i) atTop (𝓝 0))
    {D : ℝ} (bd : ∀ i, |q i| ≤ D) (u : ℝ) :
    Tendsto (fun i => q i * (h i * u) / l i) atTop (𝓝 0) := by
  have lim : Tendsto (fun i => D * |(h i/l i)*u|) atTop (𝓝 0) := by
    simpa using ((ratio.mul_const u).abs.const_mul D)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) lim
  rw [sub_zero,Real.norm_eq_abs,show q i * (h i * u) / l i = q i * ((h i/l i)*u) by ring,
    abs_mul]
  exact mul_le_mul_of_nonneg_right (bd i) (abs_nonneg _)

/-- The charts may be specified before extracting the subsequence. -/
theorem prescribed_profiles {K : Set Plane} (hK : Body K) {B V a b : ℝ}
    (pB : 0 < B) (hv : 2 ≤ V) (pa : 0 < a) (pb : 0 < b)
    (gap : 4*(1+b) < V*((1/8)*min (1/B) a)) :
    ∃ C s₀ : ℝ, 0 < C ∧ ∀ {δ D : ℝ}, 0 < δ →
      ∀ (n : ℕ → Plane) (s h : ℕ → ℝ),
      ∀ (A : ∀ i, SideChart K (n i) δ D), Tendsto s atTop atTop →
      (∀ i, ‖n i‖ = 1) → (∀ i, s₀ ≤ s i) →
      (∀ i, GoodScale (surface (body hK)) B V (n i) (s i)) →
      (∀ i, a*Real.exp (-s i) ≤ h i) → (∀ i, h i ≤ b*Real.exp (-s i)) →
      ∃ (r l : ℕ → ℝ) (τ : ℕ → ℕ) (d : ChordSides),
        StrictMono τ ∧
        (∀ i, 0 < r i ∧ 0 < l i ∧ r i*l i = Real.exp (-s i) ∧
          (surface (body hK)).real (ball (n i) (r i)) ≤ l i ∧
          l i ≤ (surface (body hK)).real (closedBall (n i) (r i))) ∧
        Tendsto r atTop (𝓝 0) ∧ Tendsto (fun i => h i/l i) atTop (𝓝 0) ∧
        (∀ u > 0, d.left u + d.right u ≤ chordEnvelope C u ∧
          Tendsto (fun j => (A (τ j)).left (h (τ j)*u) / l (τ j)) atTop (𝓝 (d.left u)) ∧
          Tendsto (fun j => (A (τ j)).right (h (τ j)*u) / l (τ j)) atTop (𝓝 (d.right u))) ∧
        (1/V^9)*(d.left 1 + d.right 1) < d.left (1/V^9) + d.right (1/V^9) ∧
        ((∃ M, ∀ u > 0, d.left u + d.right u ≤ M) ↔ BoundedPhase d.domain d.graph) := by
  obtain ⟨C,s₀,pc,profiles⟩ := good_chord_profile hK pB hv pa pb gap
  refine ⟨C,s₀,pc,fun {δ D} pd n s h A big hn late good lo hi => ?_⟩
  obtain ⟨r,l,φ,P,str,_,scale,lim,top,bot,_⟩ := profiles n s h big hn late good lo hi
  have ph (i : ℕ) := (mul_pos pa (Real.exp_pos _)).trans_le (lo i)
  have zero : Tendsto h atTop (𝓝 0) := by
    have upper : Tendsto (fun i => b*Real.exp (-s i)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp big).const_mul b
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper (fun i => (ph i).le) hi
  have shrink : Tendsto r atTop (𝓝 0) := by
    have pm : 0 < (surface (body hK)).real univ :=
      (scale 0).2.1.trans_le ((scale 0).2.2.2.2.trans (measureReal_mono (subset_univ _)))
    apply Metric.tendsto_nhds.mpr
    intro ε pe
    have pos := lt_min pe zero_lt_one
    let d := min ε 1
    have tiny : 0 < d * (surface (body hK)).real univ / (B*(3/d)^8) := by
      unfold d
      positivity
    filter_upwards [(Real.tendsto_exp_neg_atTop_nhds_zero.comp big).eventually
      (gt_mem_nhds tiny)] with i hi'
    obtain ⟨pr,pl,e,lb,ub⟩ := scale i
    rw [Real.dist_eq,sub_zero,abs_of_pos pr]
    exact lt_of_lt_of_le (small_radius hK (hn i) pos (min_le_right _ _) pB pl
      ((good i).upper_of_balanced pr e lb ub) (e.trans_lt hi')) (min_le_left _ _)
  have ratio : Tendsto (fun i => h i/l i) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => div_nonneg (ph i).le (scale i).2.1.le)
      (fun i => ?_) (show Tendsto (fun i => b*r i) atTop (𝓝 0) by simpa using shrink.const_mul b)
    rw [div_le_iff₀ (scale i).2.1,mul_assoc,(scale i).2.2.1]
    exact hi i
  obtain ⟨ψ,d,mono,ends⟩ := extract_sides (n := n ∘ φ) (h := h ∘ φ) (l := l ∘ φ)
    (L := P.height) (fun i => A (φ i)) pd (fun i => ph _) (fun i => (scale _).2.1)
    (zero.comp str.tendsto_atTop) (fun u pu => (lim u pu).2)
  have pv : 1 ≤ V := by linarith
  have u : 1/V^9 ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (by positivity : 0 < V^9)).mpr (one_le_pow₀ pv)⟩
  have bend : (1/V^9)*(d.left 1+d.right 1) < d.left (1/V^9)+d.right (1/V^9) := by
    rw [(ends _ u.1).1,(ends 1 zero_lt_one).1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left top u.1.le)
      ((sub_pos.mp (CurvatureProfile.bend_gap hv gap)).trans_le bot)
  refine ⟨r,l,φ ∘ ψ,d,str.comp mono,scale,shrink,ratio,fun t pt => ?_,bend,?_⟩
  · exact ⟨(ends t pt).1.trans_le (lim t pt).1,(ends t pt).2⟩
  · constructor
    · rintro ⟨M,bd⟩
      exact d.bounded bd u bend
    · intro bounded
      refine ⟨volume.real d.domain,fun t pt => ?_⟩
      rw [← d.length pt,phaseLength]
      exact measureReal_mono (fun _ hx => hx.1) bounded.bound.measure_lt_top.ne

theorem side_profiles {K : Set Plane} (hK : Body K) {B V a b : ℝ}
    (pB : 0 < B) (hv : 2 ≤ V) (pa : 0 < a) (pb : 0 < b)
    (gap : 4*(1+b) < V*((1/8)*min (1/B) a)) :
    ∃ C s₀ δ D : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ (n : ℕ → Plane) (s h : ℕ → ℝ), Tendsto s atTop atTop →
      (∀ i, ‖n i‖ = 1) → (∀ i, s₀ ≤ s i) →
      (∀ i, GoodScale (surface (body hK)) B V (n i) (s i)) →
      (∀ i, a*Real.exp (-s i) ≤ h i) → (∀ i, h i ≤ b*Real.exp (-s i)) →
      ∃ (r l : ℕ → ℝ) (τ : ℕ → ℕ) (A : ∀ i, SideChart K (n i) δ D) (d : ChordSides),
        StrictMono τ ∧
        (∀ i, 0 < r i ∧ 0 < l i ∧ r i*l i = Real.exp (-s i) ∧
          (surface (body hK)).real (ball (n i) (r i)) ≤ l i ∧
          l i ≤ (surface (body hK)).real (closedBall (n i) (r i))) ∧
        Tendsto r atTop (𝓝 0) ∧ Tendsto (fun i => h i/l i) atTop (𝓝 0) ∧
        (∀ u > 0, d.left u + d.right u ≤ chordEnvelope C u ∧
          Tendsto (fun j => (A (τ j)).left (h (τ j)*u) / l (τ j)) atTop (𝓝 (d.left u)) ∧
          Tendsto (fun j => (A (τ j)).right (h (τ j)*u) / l (τ j)) atTop (𝓝 (d.right u))) ∧
        (1/V^9)*(d.left 1 + d.right 1) < d.left (1/V^9) + d.right (1/V^9) ∧
        ((∃ M, ∀ u > 0, d.left u + d.right u ≤ M) ↔ BoundedPhase d.domain d.graph) := by
  obtain ⟨C,s₀,pc,get⟩ := prescribed_profiles hK pB hv pa pb gap
  obtain ⟨δ,D,pd,charts⟩ := side_charts hK
  refine ⟨C,s₀,δ,D,pc,pd,fun n s h big hn late good lo hi => ?_⟩
  let A (i : ℕ) := (charts (n i) (hn i)).some
  obtain ⟨r,l,τ,d,rest⟩ := get pd n s h A big hn late good lo hi
  exact ⟨r,l,τ,A,d,rest⟩

end Matheron.Contact
