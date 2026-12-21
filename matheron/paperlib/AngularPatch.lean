import AnchorDates
import AngularAnchor
import AngularPacking

/-! Compact angular data for the comparison argument. A linear
lower density on the starting set makes the larger trial radii
in the short selection lemma uniformly small. -/
open Set MeasureTheory Metric
noncomputable section
namespace Matheron.Contact

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [IsFiniteMeasure μ]

structure AngularPatch (μ : Measure X) where
  F : Set X
  start : Set X
  sub : start ⊆ F
  compact : IsCompact start
  mass : μ start ≠ 0
  atom : ∀ u ∈ start, μ {u} = 0
  x : X → ℝ
  loc : ℂ → X
  cont : ContinuousOn x start
  inv : ∀ u ∈ start, loc (x u) = u
  dist_le : ∀ u ∈ start, ∀ w : ℂ, dist u (loc w) ≤ |x u - w.re|
  chart : ∀ u ∈ F, ∀ v ∈ F, dist u v ≤ |x u - x v| ∧ |x u - x v| ≤ 2*dist u v
  δ : ℝ
  c : ℝ
  radius : 0 < δ
  density : 0 < c
  lower : ∀ u ∈ start, ∀ r : ℝ, 0 < r → r < δ → c*r ≤ μ.real (ball u r)
  open_loss : ∀ u ∈ start, ∀ r : ℝ, 0 < r → r < δ →
    μ.real (ball u r \ F) ≤ μ.real (ball u r)/4
  closed_share : ∀ u ∈ start, ∀ r : ℝ, 0 < r → r < δ →
    μ.real (closedBall u r)/4 ≤ μ.real (F ∩ closedBall u r)

theorem AngularPatch.total (P : AngularPatch μ) : 0 < μ.real univ :=
  (ENNReal.toReal_pos P.mass (measure_ne_top μ _)).trans_le (measureReal_mono (subset_univ _))

theorem AngularPatch.short_density (P : AngularPatch μ) :
    ∃ a : ℕ, ∀ s : ℝ, a ≤ s → ∀ u ∈ P.start, ∀ T : RadiusTrack μ u, ∀ ρ : ℝ, T.r s ≤ ρ →
      Real.exp (-s)/(T.r s)^3 * ρ^2 ≤ μ.real (closedBall u ρ) →
      μ.real (closedBall u ρ)/4 ≤ μ.real (P.F ∩ closedBall u ρ) := by
  let R := min (P.δ/2) (P.c*P.δ^2/μ.real univ)
  have pd := P.radius
  have pc := P.density
  have pm := P.total
  have pr : 0 < R := by unfold R; positivity
  have rd : R < P.δ := (min_le_left _ _).trans_lt (half_lt_self pd)
  obtain ⟨a,ha⟩ := exists_nat_gt (-Real.log (R*(P.c*R)))
  refine ⟨a,fun s hs u hu T ρ hr hit => ?_⟩
  have low : T.r s < R := by
    by_contra! h
    have m := (P.lower u hu R pr rd).trans
      ((measureReal_mono (ball_subset_ball h)).trans (T.lower s))
    have less : Real.exp (-s) < R*(P.c*R) := by
      rw [← Real.exp_log (show 0 < R*(P.c*R) by positivity),Real.exp_lt_exp]
      linarith
    exact less.not_ge ((mul_le_mul h m (by positivity) (T.pos s).le).trans_eq (T.scale s))
  have p := T.pos s
  apply P.closed_share u hu ρ (p.trans_le hr)
  have small : P.c * T.r s ≤ T.l s :=
    (P.lower u hu _ p (low.trans rd)).trans (T.lower s)
  have upper := hit.trans (measureReal_mono (subset_univ _))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),← T.scale] at upper
  have l : T.l s * ρ^2 ≤ μ.real univ * T.r s ^ 2 := by
    apply le_of_mul_le_mul_left _ p
    convert upper using 1 <;> ring
  have b : P.c * ρ^2 ≤ μ.real univ * T.r s := by
    apply le_of_mul_le_mul_left _ p
    linarith only [l,mul_le_mul_of_nonneg_right small (sq_nonneg ρ)]
  have strict := (lt_div_iff₀ pm).mp (low.trans_le (min_le_right _ _))
  by_contra! h
  linarith only [strict,b,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pd.le h 2) pc.le]

/-- At each tested centre only one lower multiplier is needed. -/
def GoodScale (μ : Measure X) (K V : ℝ) (u : X) (s : ℝ) : Prop :=
  ∃ r l : ℝ, 0 < r ∧ r*l = Real.exp (-s) ∧ μ.real (ball u r) ≤ l ∧
    l ≤ μ.real (closedBall u r) ∧
    (∀ U : ℝ, 2 ≤ U → μ.real (ball u (U*r)) ≤ K*U^8*l) ∧
    l/(K*V^8) ≤ μ.real (ball u (r/V))

variable {K V : ℝ}

omit [IsFiniteMeasure μ] in
theorem GoodScale.of_pass {u : X} (T : RadiusTrack μ u) {n : ℕ}
    (pass : ¬ T.failure K V n) : GoodScale μ K V u (n+1/2) := by
  let s := (n:ℝ)+1/2
  refine ⟨T.r s,T.l s,T.pos s,T.scale s,T.lower s,T.upper s,?_,?_⟩
  · intro U hu
    by_contra! h
    exact pass (Or.inl ⟨U,hu,by simpa only [Int.cast_natCast] using h⟩)
  · by_contra! h
    exact pass (Or.inr (by simpa only [Int.cast_natCast] using h))

omit [IsFiniteMeasure μ] in
theorem GoodScale.of_short {u : X} {r h s : ℝ} (hk : 131072 ≤ K) (hv : 2 ≤ V)
    (mid : h = Real.exp (-s)) (pr : 0 < r) (lo : μ.real (ball u r) ≤ h/r)
    (hi : h/r ≤ μ.real (closedBall u r))
    (bounds : ∀ U : ℝ, 2 ≤ U → μ.real (ball u (U*r)) ≤ 131072*U^8*(h/r) ∧
      (h/r)/(131072*U^8) ≤ μ.real (ball u (r/U))) : GoodScale μ K V u s := by
  have ph : 0 < h := mid.symm ▸ Real.exp_pos _
  refine ⟨r,h/r,pr,(mul_div_cancel₀ _ pr.ne').trans mid,?_⟩
  exact ⟨lo,hi,fun U hu => (bounds U hu).1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk (by positivity)) (by positivity)),
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hk (by positivity))).trans (bounds V hv).2⟩

theorem GoodScale.of_long [BorelSpace X] (m : 0 < μ.real univ) {u : X} {s : ℝ}
    (hk : 131072 ≤ K) (hv : 2 ≤ V)
    (test : ∀ r l : ℝ, 0 < r → r*l = Real.exp (-s) → μ.real (ball u r) ≤ l →
      l ≤ μ.real (closedBall u r) → ∀ U : ℝ, 2 ≤ U → μ.real (ball u (U*r)) ≤ U*l ∧
        l/(32*U^2) ≤ μ.real (ball u (r/U))) : GoodScale μ K V u s := by
  obtain ⟨r,pr,lo,hi⟩ := balanced_radius μ m u (Real.exp_pos (-s))
  have eq := mul_div_cancel₀ (Real.exp (-s)) pr.ne'
  have bounds := test _ _ pr eq lo hi
  have cmp (U : ℝ) (hu : 2 ≤ U) : 32*U^2 ≤ K*U^8 :=
    mul_le_mul (by linarith) (pow_le_pow_right₀ (by linarith) (by decide)) (sq_nonneg _)
      (by linarith)
  refine ⟨r,_,pr,eq,lo,hi,fun U hu => (bounds U hu).1.trans
    (mul_le_mul_of_nonneg_right ((show U ≤ 32*U^2 by nlinarith).trans (cmp U hu)) (by positivity)),?_⟩
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (cmp V hv)).trans (bounds V hv).2

end Matheron.Contact
