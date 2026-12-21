import AngularPatch

/-! A zero-free neighbourhood at a good radius suffices. All the
comparison centres and all long groups are constructed below. -/
open Set MeasureTheory Metric
noncomputable section
namespace Matheron.Contact

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

theorem AngularPatch.covering (P : AngularPatch μ) {K V ε s₀ : ℝ} {N : ℂ → ℝ → ℝ}
    (hk : max 131072 (Real.exp 1) ≤ K) (hv : 2 ≤ V) (he : 0 < ε) (sm : ε ≤ 1)
    (H : ℂ → ℝ → Prop)
    (localBand : ∀ y ∈ P.F, ∀ s ≥ s₀, GoodScale μ K V y s →
      ∀ t : ℝ, |t-s| ≤ 1 → H (P.x y) t)
    (counts : ∀ y a b, a ≤ b → (∀ t ∈ Icc a b, H y t) →
      ∃ q, circleCount N ε y a q ∧ circleCount N ε y b q) :
    Liu.AngularCovering N := by
  let C := max 4 (2 * Real.sqrt (μ.real univ) * Real.exp 1)
  have hc : 0 ≤ C := le_trans (by norm_num : (0:ℝ) ≤ 4) (le_max_left _ _)
  apply Liu.AngularCovering.of_comparisons μ P.compact P.mass P.atom P.x P.cont P.loc P.inv
    P.dist_le hc he sm ((le_max_right _ _).trans hk) hv
  obtain ⟨a,share⟩ := P.short_density
  obtain ⟨b,hb⟩ := exists_nat_gt (max (2*s₀) (-2*Real.log P.δ))
  obtain ⟨M,hm⟩ := exists_nat_gt (μ.real univ)
  obtain ⟨c,lev⟩ := uniform_small_levels P.compact P.atom (max M 4)
  obtain ⟨e,outer⟩ := uniform_outer P.compact P.atom
  refine ⟨max a (max b (max c e)),fun u hu => ?_⟩
  obtain ⟨T⟩ := RadiusTrack.exists_track P.total u
  refine ⟨T,fun n hn => ?_⟩
  let s := (n:ℝ)+1/2
  let d := T.midLevel n
  have high := hb.trans_le (Nat.cast_le.mpr (show b ≤ n by omega))
  have late := (le_max_left _ _).trans_lt high
  have tiny := (le_max_right _ _).trans_lt high
  have nn := Nat.cast_nonneg (α := ℝ) n
  have hs : s₀ ≤ s := by unfold s; linarith
  have big : max M 4 ≤ d := Nat.le_floor ((lev n (by omega) u hu).1 T).le
  have hd : 4 ≤ d := (le_max_right _ _).trans big
  have pd : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have k := (le_max_left _ _).trans hk
  by_cases fail : T.failure K V n
  case neg =>
    left
    apply counts _ _ _ (by push_cast; linarith)
    intro t ht
    apply localBand u (P.sub hu) s hs (GoodScale.of_pass T fail)
    unfold s
    push_cast at ht
    exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine Or.inr ⟨fail,fun _ => ?_,fun long => ?_⟩
  · have eq : Real.exp (-s)/T.r s = T.l s := by
      rw [← T.scale,mul_div_cancel_left₀ _ (T.pos s).ne']
    obtain ⟨y,hy,near,r,pr,lo,hi,tests⟩ := short_anchor μ P.x (P.sub hu) P.chart
      (n := n) (d := d) (h := Real.exp (-s)) rfl (T.pos s)
      (by rw [eq]; exact T.lower s) (by rw [eq]; exact T.upper s)
      (by rw [eq]; exact Nat.lt_floor_add_one (T.index s))
      (share s ((Nat.cast_le.mpr (show a ≤ n by omega)).trans (by unfold s; linarith)) u hu T)
    have ready := GoodScale.of_short k hv (s := s) rfl pr lo hi tests
    obtain ⟨q,left,right⟩ := counts (P.x y) ((n:ℝ)-1/2) (n+3/2) (by linarith)
      (fun t ht => localBand y hy s hs ready t (by
        unfold s; exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩))
    refine ⟨P.x y,q,?_,left,right⟩
    rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    refine near.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Real.exp_pos _).le))
    rw [show 1-(n:ℝ)+3*d/2 = 1+(-(n:ℝ)+3*d/2) by ring,Real.exp_add]
    ring
  · change LongCell μ u n d at long
    have nd : 30*(d:ℝ) ≤ n := by exact_mod_cast long.1
    have rad : Real.exp (-(n:ℝ)+10*d) < P.δ := by
      rw [← Real.exp_log P.radius,Real.exp_lt_exp]
      linarith
    have tot : μ.real univ ≤ Real.exp (4*(d:ℝ)) := by
      have m := hm.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans big))
      linarith [Real.add_one_le_exp (4*(d:ℝ))]
    have loss := P.open_loss u hu _ (Real.exp_pos _) rad
    have bound : outerMass μ u n d ≤ 1 := by
      exact outer n d (by omega) long.1 u hu
    have pos := (half_pos (Real.exp_pos _)).trans_le long.2.1
    let j := ⌊-Real.log (outerMass μ u n d)⌋₊
    have level : AtLevel μ u n d j := ⟨long,Nat.floor_le
      (neg_nonneg.mpr (Real.log_nonpos pos.le bound)),Nat.lt_floor_add_one _⟩
    obtain ⟨y,hy,near,tests⟩ := long_anchor μ P.x P.chart (P.sub hu) hd level tot loss
    obtain ⟨q,left,right⟩ := counts (P.x y) ((n:ℝ)-4*d) (n+4*(d:ℝ)) (by linarith)
      (fun t ht => localBand y hy t (by linarith [ht.1])
        (GoodScale.of_long P.total k hv (fun r l => tests t r l
          (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩))) t (by simp))
    refine ⟨P.x y,q,?_,left,right⟩
    rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact near.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

end Matheron.Contact
