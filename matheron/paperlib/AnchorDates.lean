import GroupBands

/-! No grouping or summability is assumed. The input consists of
comparisons for single failed dates, before grouping by mass. -/
open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace Matheron.Contact

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  {loc : ℂ → X} {N : ℂ → ℝ → ℝ} {ε C K V : ℝ} {z : ℂ}

def RadiusTrack.midLevel {u : X} (T : RadiusTrack μ u) (n : ℕ) :=
  ⌊T.index ((n:ℝ)+1/2)⌋₊

def RadiusTrack.comparisons {u : X} (T : RadiusTrack μ u) (N : ℂ → ℝ → ℝ)
    (ε C K V : ℝ) (z : ℂ) (n : ℕ) : Prop :=
  let d := T.midLevel n
  stableAt N ε z n ∨ T.failure K V n ∧
    (¬ LongCell μ u n d → ComparisonAt N ε z (C*Real.exp (-(n:ℝ)+3*d/2)) (n-1/2) (n+3/2)) ∧
    (LongCell μ u n d → ComparisonAt N ε z (C*Real.exp (-(n:ℝ)+2*d)) (n-4*(d:ℝ)) (n+4*(d:ℝ)))

variable [IsFiniteMeasure μ]

theorem RadiusTrack.cover {a J : ℕ} (T : RadiusTrack μ (loc z))
    (cmp : ∀ n, a ≤ n → T.comparisons N ε C K V z n)
    (large : ∀ n, a ≤ n → ((max J 4 : ℕ):ℝ) < T.index ((n:ℝ)+1/2))
    (outer : ∀ n d : ℕ, a ≤ n → 30*d ≤ n → outerMass μ (loc z) n d ≤ 1)
    (late : ∀ n d j, a ≤ n → AtLevel μ (loc z) n d j → J ≤ j) :
    CellCover μ loc N ε C K V J a z := by
  let d := T.midLevel
  let S := {n | a ≤ n ∧ ¬ stableAt N ε z n ∧ ¬ LongCell μ (loc z) n (d n)}
  let L (j : ℕ) := {n | a ≤ n ∧ ¬ stableAt N ε z n ∧ AtLevel μ (loc z) n (d n) j}
  have lev (n : ℕ) (hn : a ≤ n) : max J 4 ≤ d n ∧
      (d n:ℝ) ≤ T.index ((n:ℝ)+1/2) ∧ T.index ((n:ℝ)+1/2) < (d n:ℝ)+1 :=
    ⟨Nat.le_floor (large n hn).le,Nat.floor_le
      ((Nat.cast_nonneg _).trans (large n hn).le),Nat.lt_floor_add_one _⟩
  apply collect_cells T S L
  · intro n hn
    by_cases ok : stableAt N ε z n
    · exact Or.inl ok
    by_cases long : LongCell μ (loc z) n (d n)
    · have p := (half_pos (Real.exp_pos _)).trans_le long.2.1
      have nonneg := neg_nonneg.mpr (Real.log_nonpos p.le (outer n _ hn long.1))
      exact Or.inr (Or.inr ⟨⌊-Real.log (outerMass μ (loc z) n (d n))⌋₊,
        hn,ok,long,Nat.floor_le nonneg,Nat.lt_floor_add_one _⟩)
    · exact Or.inr (Or.inl ⟨hn,ok,long⟩)
  · rintro n ⟨hn,bad,small⟩
    obtain ⟨pay,comp,_⟩ := (cmp n hn).resolve_left bad
    obtain ⟨h,lo,hi⟩ := lev n hn
    have site : ShortSite μ (loc z) n (d n) := ⟨T.short_mass n _ lo,small⟩
    obtain ⟨b,hb,mem,eq⟩ := short_band ((le_max_left J 4).trans h) site (comp small)
    exact ⟨b,hb,mem,by rw [eq]; exact hi.le,pay⟩
  · intro j ne
    refine long_band (d := d) ne (fun n hn => (le_max_right _ _).trans (lev n hn.1).1)
      (fun _ hn => hn.2.2) ?_ ?_
    · intro n hn
      have mass := T.short_mass n _ (lev n hn.1).2.1
      simpa only [measureReal_def, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top mass
    · rintro n ⟨hn,bad,level⟩
      exact ⟨late _ _ _ hn level,((cmp n hn).resolve_left bad).2.2 level.1⟩

theorem uniform_outer [BorelSpace X] {F : Set X} (k : IsCompact F)
    (atom : ∀ u ∈ F, μ {u} = 0) :
    ∃ a : ℕ, ∀ n d : ℕ, a ≤ n → 30*d ≤ n → ∀ u ∈ F, outerMass μ u n d ≤ 1 := by
  obtain ⟨δ,pδ,bd⟩ := uniform_small_balls μ k atom zero_lt_one
  obtain ⟨a,ha⟩ := exists_nat_gt (-2 * Real.log δ)
  refine ⟨a,fun n d hn hd u hu => ?_⟩
  have large := ha.trans_le (Nat.cast_le.mpr hn)
  have scale : 30 * (d:ℝ) ≤ n := by exact_mod_cast hd
  have rad : Real.exp (-(n:ℝ) + 10*d) ≤ δ := by
    rw [← Real.exp_log pδ,Real.exp_le_exp]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  exact (measureReal_mono (ball_subset_closedBall.trans
    (closedBall_subset_closedBall rad))).trans (bd u hu).le

end Matheron.Contact

namespace Matheron.Liu
open Contact

theorem AngularCovering.of_comparisons {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] {F : Set X} (k : IsCompact F)
    (pos : μ F ≠ 0) (atom : ∀ u ∈ F, μ {u} = 0) (x : X → ℝ) (cont : ContinuousOn x F)
    (loc : ℂ → X) (inv : ∀ u ∈ F, loc (x u) = u)
    (d : ∀ u ∈ F, ∀ w : ℂ, dist u (loc w) ≤ |x u - w.re|)
    {N : ℂ → ℝ → ℝ} {ε C K V : ℝ} (hc : 0 ≤ C) (he : 0 < ε) (sm : ε ≤ 1)
    (hk : Real.exp 1 ≤ K) (hv : 2 ≤ V)
    (dates : ∃ a : ℕ, ∀ u ∈ F, ∃ T : RadiusTrack μ u, ∀ n, a ≤ n →
      T.comparisons N ε C K V (x u) n) :
    AngularCovering N := by
  apply AngularCovering.of_cells μ k pos atom x cont loc inv d hc he sm hk hv
  intro J
  obtain ⟨a,cmp⟩ := dates
  obtain ⟨b,large⟩ := uniform_small_levels k atom (max J 4)
  obtain ⟨c,outer⟩ := uniform_outer k atom
  refine ⟨max a (max b c),fun u hu => ?_⟩
  obtain ⟨T,hT⟩ := cmp u hu
  have data : ∃ T : RadiusTrack μ (loc (x u)), ∀ n, a ≤ n → T.comparisons N ε C K V (x u) n := by
    rw [inv u hu]
    exact ⟨T,hT⟩
  obtain ⟨S,hS⟩ := data
  refine S.cover (fun n hn => hS n (by omega)) ?_ ?_ ?_
  · intro n hn
    exact (large n (by omega) _ (by rw [inv u hu]; exact hu)).1 S
  · intro n e hn hd
    rw [inv u hu]
    exact outer n e (by omega) hd u hu
  · intro n e j hn level
    rw [inv u hu] at level
    exact (le_max_left J 4).trans ((large n (by omega) u hu).2 e j level)

end Matheron.Liu
