import TangentProfiles
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
The block extraction in §8.25. We index the zeros from one. The potential
indexed by zero is therefore the left endpoint of the first possible block.
-/
namespace Matheron.Contact

/-- At time t exactly the first q mean log radii are at most t. -/
def Threshold (P : ℕ → ℝ) (t : ℝ) (q : ℕ) : Prop :=
  ∀ k : ℕ, P k - P (k + 1) ≤ t ↔ k + 1 ≤ q

theorem threshold_exists {P : ℕ → ℝ} {t : ℝ}
    (mono : Monotone (fun k : ℕ => P k - P (k + 1)))
    (event : ∃ k : ℕ, t < P k - P (k + 1)) : ∃ q, Threshold P t q := by
  classical
  refine ⟨Nat.find event, ?_⟩
  intro k
  constructor
  · intro h
    by_contra! hq
    have hl : Nat.find event ≤ k := by omega
    exact (not_lt_of_ge h) ((Nat.find_spec event).trans_le (mono hl))
  · intro hk
    exact le_of_not_gt (Nat.find_min event (show k < Nat.find event by omega))

structure Sample where
  P : ℕ → ℝ
  time : ℝ
  count : ℕ
  cut : Threshold P time count

def Sample.delta (x : Sample) (l m : ℕ) := x.P l - x.P (l + m)

/-- The indices in (l,l+m] are above the threshold at x and below it
at y. The two samples need not use the same smoothing radius. -/
theorem packet_gap (x y : Sample) {l m : ℕ} {gap : ℝ}
    (lo : x.count ≤ l) (hi : l + m ≤ y.count) (sep : gap ≤ x.time - y.time) :
    m * gap ≤ |x.delta l m - y.delta l m| := by
  refine (potential_gap x.P y.P l m gap ?_).trans (le_abs_self _)
  intro k lk km
  have above : x.time < x.P k - x.P (k + 1) := lt_of_not_ge (fun h => by
    have := (x.cut k).mp h
    omega)
  exact sep.trans (sub_le_sub above.le ((y.cut k).mpr (by omega)))

/-- For a short cell gap is 1/2. For a long group it is the mass level
d of its last cell. The minimum and maximum can occur at different times. -/
structure Comparison where
  level : ℕ
  first : Sample
  last : Sample
  left : Sample
  right : Sample
  same : left.count = right.count
  gap : ℝ
  pos : 0 < gap
  start : gap ≤ first.time - left.time
  finish : gap ≤ right.time - last.time

noncomputable def Comparison.cost (b : Comparison) (s m : ℕ) : ℝ :=
  max |b.first.delta s m - b.left.delta s m|
    |b.right.delta s m - b.last.delta s m| / b.gap

/-- The two alternatives of (102), normalized by the time gap. -/
theorem Comparison.charge (b : Comparison) {s m : ℕ}
    (lo : b.first.count ≤ s) (hi : s + m ≤ b.last.count)
    (side : s + m ≤ b.left.count ∨ b.left.count ≤ s) :
    (m : ℝ) ≤ b.cost s m := by
  apply (le_div_iff₀ b.pos).mpr
  rcases side with h | h
  · exact (packet_gap b.first b.left lo h b.start).trans (le_max_left _ _)
  · exact (packet_gap b.right b.last (b.same ▸ h) hi b.finish).trans (le_max_right _ _)

/-- The allocation with γ = 1/(16c) has a strictly subcritical budget.
Integer division is handled before summing, including at the cutoff. -/
theorem cubic_budget (levels : Finset ℕ) {N : ℕ} (hN : 0 < N) (c : ℕ) :
    (∑ j ∈ levels, c * (j + 1) * (4 * (N / (16 * c * (j + 1)^3)))) < N := by
  let B (j : ℕ) := N / (16 * c * (j + 1)^3)
  let F (j : ℕ) := N / (2 * (j + 1))
  let cost (j : ℕ) := c * (j + 1) * (4 * B j)
  have step (j : ℕ) : cost j + F (j + 1) ≤ F j := by
    apply (Nat.le_div_iff_mul_le (show 0 < 2 * (j + 1) by omega)).mpr
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < j + 2 by omega)
    have hb : B j * (16 * c * (j + 1)^3) ≤ N := Nat.div_mul_le_self _ _
    have hf : F (j + 1) * (2 * (j + 2)) ≤ N := Nat.div_mul_le_self _ _
    calc
      _ = (B j * (8 * c * (j + 1)^2)) * (j + 2) +
          (F (j + 1) * (2 * (j + 2))) * (j + 1) := by dsimp only [cost]; ring
      _ ≤ (B j * (8 * c * (j + 1)^2)) * (2 * (j + 1)) + N * (j + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_right _ hf)
      _ = B j * (16 * c * (j + 1)^3) + N * (j + 1) := by ring
      _ ≤ N + N * (j + 1) := Nat.add_le_add_right hb _
      _ = N * (j + 2) := by ring
  have partialBound (k : ℕ) : (∑ j ∈ Finset.range k, cost j) + F k ≤ F 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_assoc]
      exact (Nat.add_le_add_left (step k) _).trans ih
  obtain ⟨k,hk⟩ := Finset.exists_nat_subset_range levels
  have h : (∑ j ∈ levels, cost j) ≤ ∑ j ∈ Finset.range k, cost j :=
    Finset.sum_le_sum_of_subset hk
  change (∑ j ∈ levels, cost j) < N
  have p := partialBound k
  have h0 : F 0 = N / 2 := rfl
  omega

def blockWidth (N c j : ℕ) := max 1 (N / (16 * c * (j + 1)^3))
def blockLimit (c j : ℕ) := 32 * c * (j + 1)^3
def blockStart (N c j k : ℕ) := N - 1 + k * blockWidth N c j

theorem grid_width (N j : ℕ) {c : ℕ} (hc : 0 < c) :
    N ≤ blockLimit c j * blockWidth N c j := by
  let d := 16 * c * (j + 1)^3
  let m := blockWidth N c j
  have hd : 0 < d := by unfold d; positivity
  have hm : 1 ≤ m := le_max_left _ _
  have hq : N / d ≤ m := le_max_right _ _
  have lt : N < (m + 1) * d := by
    apply lt_of_not_ge
    intro h
    have := (Nat.le_div_iff_mul_le hd).2 h
    omega
  calc
    N ≤ (m + 1) * d := lt.le
    _ ≤ (2 * m) * d := Nat.mul_le_mul_right _ (by omega)
    _ = blockLimit c j * m := by dsimp only [d,blockLimit]; ring

/-- Crossings need only be covered, not partitioned. In particular a
group can include more indices than actually crossed at its own cells. -/
def Covers (G : Set Comparison) (c J N : ℕ) : Prop :=
  ∃ (M : ℕ → ℕ) (a b : ℕ) (groups : Finset Comparison),
    a ≤ b ∧ M a < N ∧ 2 * N ≤ M b ∧
    (∀ i ∈ groups, i ∈ G ∧ J ≤ i.level) ∧
    (∀ j, (groups.filter fun i => i.level = j).card ≤ c * (j + 1)) ∧
    ∀ n, a ≤ n → n < b → ∀ k ∈ Finset.Ico N (2 * N),
      M n < k → k ≤ M (n + 1) → ∃ i ∈ groups, i.first.count < k ∧ k ≤ i.last.count

/-- Only increasing steps need a witness. Taking a finite image counts
a single long comparison once even if many steps use it. -/
theorem covers_of_unbounded {G : Set Comparison} {c J N a : ℕ} {M : ℕ → ℕ}
    (escape : ∀ t n : ℕ, ∃ b ≥ n, t ≤ M b) (low : M a < N)
    (step : ∀ n, a ≤ n → M n < M (n + 1) → ∃ i ∈ G, J ≤ i.level ∧
      i.first.count ≤ M n ∧ M (n + 1) ≤ i.last.count)
    (cap : ∀ S : Finset Comparison, (∀ i ∈ S, i ∈ G ∧ J ≤ i.level) →
      ∀ j, (S.filter fun i => i.level = j).card ≤ c * (j + 1)) :
    Covers G c J N := by
  classical
  obtain ⟨b,hab,high⟩ := escape (2*N) a
  let T := (Finset.Ico a b).filter fun n => M n < M (n+1)
  have ex (n : ↥T) : ∃ i ∈ G, J ≤ i.level ∧
      i.first.count ≤ M n.val ∧ M (n.val + 1) ≤ i.last.count := by
    obtain ⟨hn,up⟩ := Finset.mem_filter.mp n.property
    exact step n.val (Finset.mem_Ico.mp hn).1 up
  let w (n : ↥T) := (ex n).choose
  have hw (n : ↥T) := (ex n).choose_spec
  let S := T.attach.image w
  have valid : ∀ i ∈ S, i ∈ G ∧ J ≤ i.level := by
    intro i hi
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨(hw n).1,(hw n).2.1⟩
  refine ⟨M,a,b,S,hab,low,high,valid,cap S valid,?_⟩
  intro n hn hb k _ hk hk'
  let t : ↥T := ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn,hb⟩,hk.trans_le hk'⟩⟩
  exact ⟨w t,Finset.mem_image_of_mem w (Finset.mem_attach T t),
    (hw t).2.2.1.trans_lt hk,hk'.trans (hw t).2.2.2⟩

/-- A finite collection of crossings forces a charge on a prescribed
grid. The grid depends on the level, never on a sample or a time. -/
theorem crossing_block {G : Set Comparison} {c J N : ℕ} (hc : 0 < c) (h : Covers G c J N) :
    ∃ j ≥ J, ∃ k < blockLimit c j, blockStart N c j k + blockWidth N c j ≤ 2*N - 1 ∧
      ∃ i ∈ G, i.level = j ∧
      (blockWidth N c j : ℝ) ≤ i.cost (blockStart N c j k) (blockWidth N c j) := by
  obtain ⟨M,a,b,groups,hab,low,high,mem,counts,cover⟩ := h
  have hN : 0 < N := by omega
  let l (i : Comparison) := max (N - 1) i.first.count
  let u (i : Comparison) := min (2 * N - 1) i.last.count
  have lower : N ≤ ∑ i ∈ groups, (u i - l i) := by
    have h := crossing_budget groups (fun i => Finset.Ioc (l i) (u i)) hab low high (by
      intro n hn hnb k hk hk₁ hk₂
      obtain ⟨i,hi,h₁,h₂⟩ := cover n hn hnb k hk hk₁ hk₂
      refine ⟨i,hi,Finset.mem_Ioc.mpr ?_⟩
      have hI := Finset.mem_Ico.mp hk
      dsimp only [l,u]
      omega)
    simpa only [Nat.card_Ioc] using h
  let levels := groups.image Comparison.level
  let B (j : ℕ) := N / (16 * c * (j + 1)^3)
  by_contra no
  apply (not_le_of_gt (cubic_budget levels hN c)) (lower.trans ?_)
  have maps : ∀ i ∈ groups, i.level ∈ levels :=
    fun _ hi => Finset.mem_image_of_mem Comparison.level hi
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun i => u i - l i)]
  refine Finset.sum_le_sum fun j _ => ?_
  calc
    _ ≤ ∑ _i ∈ groups.filter (fun i => i.level = j), 4 * B j := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hg,eq⟩ := Finset.mem_filter.mp hi
      subst j
      let m := blockWidth N c i.level
      have hm : 1 ≤ m := le_max_left _ _
      have hb : m = 1 ∨ m ≤ B i.level := by
        change max 1 (B i.level) = 1 ∨ max 1 (B i.level) ≤ B i.level
        omega
      by_cases size : l i + 4 * m ≤ u i ∨ (m = 1 ∧ l i < u i)
      · obtain ⟨k,hs,he,side⟩ := aligned_block (N-1) (l i) (u i) m i.left.count
          (le_max_left _ _) hm size
        have fit : N - 1 + k * m + m ≤ 2 * N - 1 := he.trans (min_le_left _ _)
        have hk : k < blockLimit c i.level := by
          by_contra! big
          have bnd : N ≤ k * m := (grid_width N i.level hc).trans (Nat.mul_le_mul_right m big)
          omega
        exact (no ⟨i.level,(mem i hg).2,k,hk,fit,i,(mem i hg).1,rfl,
          i.charge ((le_max_right _ _).trans hs) (he.trans (min_le_right _ _)) side⟩).elim
      · omega
    _ ≤ c * (j + 1) * (4 * B j) := by
      rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
      exact Nat.mul_le_mul_right _ (counts j)

end Matheron.Contact
