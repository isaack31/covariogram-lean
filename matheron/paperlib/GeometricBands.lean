import CellWindows
import SlopeProbability
import JensenCounts

/-! The angular covering follows from the actual short and long
comparison windows. Neither a probability on slopes, a measurable
choice of witnesses nor a numerical budget is an input. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Matheron.Contact

theorem price_estimate {j : ℕ} {K D : ℝ} (hk : 0 ≤ K) (hd : 0 ≤ D) :
    farPrice K j ≤ nearPrice K j ∧
    nearPrice K j * ENNReal.ofReal (D * ((j:ℝ)+1)^2 * Real.exp (-(j:ℝ)/5)) +
      farPrice K j ≤ envelope (K*D + K) (1/5) j := by
  have p := Nat.cast_nonneg (α := ℝ) j
  have q : 1 ≤ (j:ℝ)+1 := by linarith
  constructor
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((Real.exp_le_one_iff.mpr (by linarith : -(j:ℝ)/5 ≤ 0)).trans q) hk)
  unfold farPrice nearPrice envelope
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have u := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) q)
    (show 0 ≤ K*Real.exp (-(j:ℝ)/5) by positivity)
  rw [show -(1/5:ℝ)*j = -(j:ℝ)/5 by ring]
  linarith only [u]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [IsFiniteMeasure μ] {loc : ℂ → X} {N : ℂ → ℝ → ℝ} {ε C K V : ℝ}

/-- The cover and the charge are local to a single starting point.
The only bounds on comparison centres are the geometric distances
in the two alternatives of CellWindow. -/
def CellCover (μ : Measure X) [IsFiniteMeasure μ] (loc : ℂ → X)
    (N : ℂ → ℝ → ℝ) (ε C K V : ℝ) (J a : ℕ) (z : ℂ) : Prop :=
  ∃ G : Set (Band N ε),
    (∀ n, a ≤ n → stableAt N ε z n ∨ ∃ b ∈ G, n ∈ b.dates) ∧
    (∀ j, Charged μ K V (loc z) j {b ∈ G | b.level = j}) ∧
    ∀ b ∈ G, J ≤ b.level ∧ ∀ n ∈ b.dates,
      CellWindow μ loc C z b.y b.level n b.left b.gap ∧
      CellWindow μ loc C z b.y b.level (n+1:ℕ) b.right b.gap

theorem cells_schedule {σ : Measure ℂ} {c : ℝ} (S : SlopeMeasure μ σ loc c)
    (hc : 0 ≤ C) (he : 0 < ε) (sm : ε ≤ 1) (hk : Real.exp 1 ≤ K) (hv : 2 ≤ V)
    (cells : ∀ J : ℕ, ∃ a : ℕ, ∀ᵐ z ∂σ, CellCover μ loc N ε C K V J a z) :
    ∃ (k : ℕ) (B : ℝ), 0 < k ∧ 0 ≤ B ∧ BandSchedule N σ ε k B (1/5) := by
  classical
  let M := max 1 (μ.real univ)
  have hm : 1 ≤ M := le_max_left _ _
  let D := c * (shortConstant M + 1)
  let A := windowConstant C ε
  have ha : 0 ≤ A := (windowConstant_pos hc he).le
  have hd : 0 ≤ D := mul_nonneg S.pos (add_nonneg (shortConstant_pos hm).le zero_le_one)
  suffices h : ScheduleWith N σ ε (A*D + A) (1/5) (fun x => Charged μ K V (loc x)) by
    obtain ⟨k,p,b⟩ := schedule_of_charges loc hk hv h
    exact ⟨k,A*D+A,p,by positivity,b⟩
  intro J
  obtain ⟨j₀,p⟩ := exists_nat_gt (4+10*C)
  let J' := max J j₀
  obtain ⟨a,ae⟩ := cells J'
  let G (z : ℂ) : Set (Band N ε) :=
    if h : CellCover μ loc N ε C K V J' a z then h.choose else ∅
  have valid (z : ℂ) (b : Band N ε) (hb : b ∈ G z) : J' ≤ b.level ∧ ∀ n ∈ b.dates,
      CellWindow μ loc C z b.y b.level n b.left b.gap ∧
      CellWindow μ loc C z b.y b.level (n+1:ℕ) b.right b.gap := by
    unfold G at hb
    split at hb
    · rename_i h
      exact h.choose_spec.2.2 b hb
    · exact (notMem_empty _ hb).elim
  refine ⟨a,G,?_,?_⟩
  · filter_upwards [ae] with z h
    refine ⟨?_,fun j _ => ?_⟩
    · intro n hn
      rcases h.choose_spec.1 n hn with stable|⟨b,hb,mem⟩
      · exact Or.inl stable
      · have hb' : b ∈ G z := by simpa only [G,dite_eq_left h] using hb
        exact Or.inr ⟨b,hb',(le_max_left _ _).trans (valid z b hb').1,mem⟩
    · simp only [G,dite_eq_left h]
      exact h.choose_spec.2.1 j
  · intro j _
    by_cases hj : J' ≤ j
    · have e := p.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hj))
      have four : 4 ≤ (j:ℝ) := by linarith
      have large : 2*C ≤ (j:ℝ)/5 := by linarith
      have one : 1 ≤ j := by exact_mod_cast (show (1:ℝ) ≤ j by linarith)
      have prices := price_estimate (j := j) ha hd
      refine ⟨NearLevel μ loc j,nearPrice A j,farPrice A j,
        ENNReal.ofReal (D*((j:ℝ)+1)^2*Real.exp (-(j:ℝ)/5)),
        S.near_bound hm (le_max_right _ _) one,prices.1,prices.2,?_⟩
      rintro z b hb rfl n hn
      obtain ⟨left,right⟩ := (valid z b hb).2 n hn
      exact ⟨left.price hc he sm four large,right.price hc he sm four large⟩
    · refine ⟨∅,0,0,0,by simp,le_rfl,by simp,?_⟩
      rintro z b hb rfl
      exact (hj (valid z b hb).1).elim

end Matheron.Contact

namespace Matheron.Liu
open Contact

theorem AngularCovering.of_cells {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {F : Set X} (k : IsCompact F) (pos : μ F ≠ 0)
    (atom : ∀ u ∈ F, μ {u} = 0) (x : X → ℝ) (cont : ContinuousOn x F)
    (loc : ℂ → X) (inv : ∀ u ∈ F, loc (x u) = u)
    (d : ∀ u ∈ F, ∀ w : ℂ, dist u (loc w) ≤ |x u - w.re|)
    {N : ℂ → ℝ → ℝ} {ε C K V : ℝ} (hc : 0 ≤ C) (he : 0 < ε) (sm : ε ≤ 1)
    (hk : Real.exp 1 ≤ K) (hv : 2 ≤ V)
    (cells : ∀ J : ℕ, ∃ a : ℕ, ∀ u ∈ F, CellCover μ loc N ε C K V J a (x u)) :
    AngularCovering N := by
  obtain ⟨σ,c,D,prob,null,bd,supp,⟨S⟩⟩ := slope_probability μ k pos atom x cont loc inv d
  have ae : ∀ J : ℕ, ∃ a : ℕ, ∀ᵐ z ∂σ, CellCover μ loc N ε C K V J a z := by
    intro J
    obtain ⟨a,h⟩ := cells J
    refine ⟨a,?_⟩
    filter_upwards [supp] with z hz
    exact hz.2 ▸ h (loc z) hz.1
  obtain ⟨k,B,hk,hB,bands⟩ := cells_schedule S hc he sm hk hv ae
  exact ⟨σ,D,ε,k,B,1/5,prob,null,bd,he,hk,hB,by norm_num,bands⟩

end Matheron.Liu
