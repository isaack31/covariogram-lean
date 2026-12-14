import TangentProfiles

/-! The time unions in (98) and (99). The variation argument uses all
overlapping windows at once, with no passage to residue classes. -/
open MeasureTheory
open scoped ENNReal
namespace Matheron.Contact

theorem window_count (S : Finset ℕ) {f : ℕ → ℝ} {a lo : ℝ} (w : ℕ)
    (dec : Antitone f) (lower : ∀ n, lo ≤ f n)
    (drop : ∀ i ∈ S, a ≤ f i - f (w+i)) :
    S.card * a ≤ (w : ℝ) * (f 0-lo) := by
  obtain ⟨N,sub⟩ := Finset.exists_nat_subset_range S
  have eq := Finset.sum_range_add f w N
  rw [add_comm w N,Finset.sum_range_add] at eq
  calc
    _ = ∑ _i ∈ S, a := by simp
    _ ≤ ∑ i ∈ S, (f i - f (w+i)) := Finset.sum_le_sum drop
    _ ≤ ∑ i ∈ Finset.range N, (f i - f (w+i)) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub fun i _ _ => sub_nonneg.mpr (dec (by omega))
    _ = ∑ i ∈ Finset.range w, (f i - f (N+i)) := by
      rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
      linarith only [eq]
    _ ≤ ∑ _i ∈ Finset.range w, (f 0-lo) :=
      Finset.sum_le_sum fun i _ => sub_le_sub (dec (Nat.zero_le _)) (lower _)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

/-- Count a relative mass loss of at least five percent. -/
theorem log_window_count (S : Finset ℕ) {mass : ℕ → ℝ} (L : ℕ) {r : ℝ}
    (hr : 0 < r) (dec : Antitone mass)
    (bad : ∀ n ∈ S, r ≤ mass (n-L) ∧ mass (n+L) ≤ 19/20 * mass (n-L)) :
    S.card * Real.log (20/19) ≤ ((2*L : ℕ) : ℝ) *
      (Real.log (max (mass 0) (r/2)) - Real.log (r/2)) := by
  let f (i : ℕ) := Real.log (max (mass (i-L)) (r/2))
  have rp : 0 < r / 2 := by positivity
  have anti : Antitone f := fun _ _ h => Real.log_le_log (rp.trans_le (le_max_right _ _))
    (max_le_max (dec (Nat.sub_le_sub_right h L)) le_rfl)
  have f0 : f 0 = Real.log (max (mass 0) (r/2)) := by simp [f]
  rw [← f0]
  refine window_count S (f := f) (2*L) anti
    (fun _ => Real.log_le_log rp (le_max_right _ _)) ?_
  intro n hn
  obtain ⟨a,b⟩ := bad n hn
  have h : max (mass (n+L)) (r/2) ≤ 19/20 * mass (n-L) := max_le b (by linarith)
  have pos := rp.trans_le (le_max_right (mass (n+L)) (r/2))
  unfold f
  rw [show 2*L+n-L = n+L by omega,le_sub_iff_add_le,
    ← Real.log_mul (by norm_num) pos.ne']
  apply Real.log_le_log (mul_pos (by norm_num) pos)
  apply le_trans _ (le_max_left _ _)
  linarith only [h]

theorem short_date_bound (S : Finset ℕ) {mass : ℕ → ℝ} (d : ℕ) {M : ℝ}
    (hm : 1 ≤ M) (h0 : mass 0 ≤ M) (dec : Antitone mass)
    (bad : ∀ n ∈ S, Real.exp (-(d:ℝ)/4) ≤ mass (n-20*d) ∧
      mass (n+20*d) ≤ 19/20 * mass (n-20*d)) :
    (S.card : ℝ) ≤ 800*d*(Real.log M + Real.log 2 + d/4) := by
  have p := Real.exp_pos (-(d:ℝ)/4)
  have t := log_window_count S (20*d) p dec bad
  have small : Real.exp (-(d:ℝ)/4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have up : Real.log (max (mass 0) (Real.exp (-(d:ℝ)/4)/2)) ≤ Real.log M :=
    Real.log_le_log ((half_pos p).trans_le (le_max_right _ _)) (max_le h0 (by linarith))
  have low : (1:ℝ)/20 ≤ Real.log (20/19) :=
    (show (1:ℝ)/20 ≤ 1 - ((20:ℝ)/19)⁻¹ by norm_num).trans
      (Real.one_sub_inv_le_log_of_pos (by norm_num))
  have u := mul_le_mul_of_nonneg_left up (show (0:ℝ) ≤ ((2*(20*d) : ℕ) : ℝ) by positivity)
  have l := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg S.card)
  rw [Real.log_div p.ne' (by norm_num),Real.log_exp] at t
  push_cast at t u
  linarith only [t,u,l]

/-- A largest witness controls the entire union, including nonmeasurable subsets. -/
theorem long_union {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) {A : Set X} (w : X) (r : ℕ → ℝ) (hr : Antitone r)
    {b : ℝ≥0∞} (witness : ∀ x ∈ A, ∃ k : ℕ, ∃ R : ℝ,
      dist x w ≤ r k ∧ r k + r k < R ∧ μ (Metric.ball x R) ≤ b) : μ A ≤ b := by
  classical
  by_cases h : A.Nonempty
  · let P (k : ℕ) := ∃ x ∈ A, ∃ R : ℝ,
      dist x w ≤ r k ∧ r k + r k < R ∧ μ (Metric.ball x R) ≤ b
    have ex : ∃ k, P k := by
      obtain ⟨x,hx⟩ := h
      obtain ⟨k,hk⟩ := witness x hx
      exact ⟨k,x,hx,hk⟩
    obtain ⟨x,_,R,dx,big,cost⟩ := Nat.find_spec ex
    refine le_trans (measure_mono ?_) cost
    intro y hy
    obtain ⟨k,S,dy,hs,ms⟩ := witness y hy
    have le : Nat.find ex ≤ k := Nat.find_min' ex ⟨y,hy,S,dy,hs,ms⟩
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt ((dist_triangle y w x).trans
      (add_le_add (dy.trans (hr le)) ((dist_comm w x).trans_le dx))) big
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

theorem long_union_exp {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) {A : Set X} (w : X) {b : ℝ≥0∞}
    (witness : ∀ x ∈ A, ∃ n d : ℕ, 1 ≤ d ∧ 30*d ≤ n ∧
      dist x w ≤ Real.exp (-(n:ℝ) + 5*d) ∧
      μ (Metric.ball x (Real.exp (-(n:ℝ) + 10*d))) ≤ b) : μ A ≤ b := by
  refine long_union μ w (fun k => Real.exp (-(k:ℝ))) ?_ ?_
  · intro i j h
    exact Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr h))
  intro x hx
  obtain ⟨n,d,hd,hn,hx',hm⟩ := witness x hx
  refine ⟨n - 5*d, _, ?_, ?_, hm⟩
  · rw [Nat.cast_sub (show 5*d ≤ n by omega)]
    push_cast
    exact hx'.trans (Real.exp_le_exp.mpr (by linarith))
  · rw [Nat.cast_sub (show 5*d ≤ n by omega)]
    push_cast
    have hp : (1:ℝ) ≤ d := by exact_mod_cast hd
    have big : (2:ℝ) < Real.exp (5*d) := by linarith [Real.add_one_le_exp (5*d)]
    rw [← two_mul,show -(n:ℝ) + 10*d = 5*d + -((n:ℝ) - 5*(d:ℝ)) by linarith,
      Real.exp_add (5*(d:ℝ))]
    exact mul_lt_mul_of_pos_right big (Real.exp_pos _)

theorem nested_small {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {B : ℕ → Set X} (dec : Antitone B) (ε : ℝ≥0∞) :
    μ {x | ∃ n, μ (B n) < ε ∧ x ∈ B n} ≤ ε := by
  classical
  by_cases h : ∃ n, μ (B n) < ε
  · refine le_trans (measure_mono ?_) (Nat.find_spec h).le
    rintro x ⟨n,hn,hx⟩
    exact dec (Nat.find_min' h hn) hx
  · have empty : {x | ∃ n, μ (B n) < ε ∧ x ∈ B n} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨n,hn,_⟩
      exact h ⟨n,hn⟩
    rw [empty,measure_empty]
    exact bot_le

/-- Sum the single-time bounds for (98) over every integer time.
For the late times, either a small outer ball covers the starting point
or the inner mass drops by at least five percent. -/
theorem short_union {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (A B : ℕ → Set X) (dec : Antitone B) (d : ℕ) {M : ℝ} (hm : 1 ≤ M)
    (h0 : μ.real (B 0) ≤ M) {cost : ℝ≥0∞} (single : ∀ n, μ (A n) ≤ cost)
    (late : ∀ n, 30*d ≤ n → ∀ x ∈ A n, x ∈ B (n-20*d) ∧
      (Real.exp (-(d:ℝ)/4) ≤ μ.real (B (n-20*d)) →
       μ.real (B (n+20*d)) ≤ 19/20 * μ.real (B (n-20*d)))) :
    μ (⋃ n, A n) ≤ ENNReal.ofReal (Real.exp (-(d:ℝ)/4)) +
      ENNReal.ofReal (30*d + 800*d*(Real.log M + Real.log 2 + d/4)) * cost := by
  let r := Real.exp (-(d:ℝ)/4)
  let m (i : ℕ) := μ.real (B i)
  let S := {n : ℕ | r ≤ m (n-20*d) ∧ m (n+20*d) ≤ 19/20 * m (n-20*d)}
  let L : ℝ := 800*d*(Real.log M + Real.log 2 + d/4)
  have ant : Antitone m := fun _ _ h => measureReal_mono (dec h)
  have bound (F : Finset ℕ) (sub : (F : Set ℕ) ⊆ S) : (F.card : ℝ) ≤ L :=
    short_date_bound F d hm h0 ant (fun _ hn => sub hn)
  have finite : S.Finite := by
    by_contra inf
    obtain ⟨N,hN⟩ := exists_nat_gt L
    obtain ⟨F,sub,e⟩ := Set.Infinite.exists_subset_card_eq inf N
    exact hN.not_ge (e ▸ bound F sub)
  let J := Finset.range (30*d) ∪ finite.toFinset
  have card : (J.card : ℝ) ≤ 30*d + L := by
    have h := Finset.card_union_le (Finset.range (30*d)) finite.toFinset
    rw [Finset.card_range] at h
    refine le_trans (Nat.cast_le.mpr h) ?_
    push_cast
    exact add_le_add le_rfl (bound _ finite.coe_toFinset.subset)
  let U := {x | ∃ n, μ (B n) < ENNReal.ofReal r ∧ x ∈ B n}
  have sub : (⋃ n, A n) ⊆ U ∪ ⋃ n ∈ J, A n := by
    intro x hx
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
    by_cases early : n < 30*d
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨n,Finset.mem_union.mpr
        (Or.inl (Finset.mem_range.mpr early)),hn⟩)
    obtain ⟨inside,drop⟩ := late n (not_lt.mp early) x hn
    by_cases large : r ≤ m (n-20*d)
    · have h : n ∈ S := ⟨large,drop large⟩
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨n,Finset.mem_union.mpr
        (Or.inr (finite.mem_toFinset.mpr h)),hn⟩)
    · left
      refine ⟨n-20*d,?_,inside⟩
      have h := (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos (-(d:ℝ)/4))).mpr (lt_of_not_ge large)
      unfold m at h
      rw [ofReal_measureReal] at h
      exact h
  refine (measure_mono sub).trans ((measure_union_le _ _).trans
    (add_le_add (nested_small μ dec _) ?_))
  refine (measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum (fun n _ => single n)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  have h := ENNReal.ofReal_le_ofReal card
  rw [ENNReal.ofReal_natCast] at h
  exact mul_le_mul_of_nonneg_right h zero_le

end Matheron.Contact
