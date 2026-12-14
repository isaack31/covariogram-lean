import ZeroBlocks
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Finiteness

/-! The measure argument at the end of §8.25. We never need a measurable
choice of a comparison or of a block. Only its cost majorant is integrated. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Matheron.Contact
variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]

/-- Integrate a uniform near/far estimate such as (98) or (99). -/
theorem per_pole_cost {μ : Measure X} {S : Set X} {G : X → ℝ≥0∞}
    {near far mass : ℝ≥0∞} (small : μ S ≤ mass)
    (inside : ∀ x ∈ S, G x ≤ near) (outside : ∀ x ∉ S, G x ≤ far) :
    (∫⁻ x, G x ∂μ) ≤ near * mass + far * μ univ := by
  have h : (∫⁻ x, S.indicator (fun _ => near) x ∂μ) ≤ near * mass := by
    refine (lintegral_indicator_le _ _).trans ?_
    rw [setLIntegral_const]
    exact mul_le_mul_of_nonneg_left small zero_le
  calc
    _ ≤ ∫⁻ x, S.indicator (fun _ => near) x + far ∂μ := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        exact (inside x hx).trans (le_add_of_nonneg_right zero_le)
      · rw [indicator_of_notMem hx,zero_add]
        exact outside x hx
    _ ≤ _ := by
      rw [lintegral_add_right _ measurable_const,lintegral_const]
      exact add_le_add h le_rfl

/-- Tonelli and Markov for a fixed pair of endpoint potentials. -/
theorem block_mass {μ : Measure X} {ν : Measure W} [SFinite μ] [SFinite ν]
    {E : Set X} {F : X → W → ℝ≥0∞} {c p A : ℝ≥0∞}
    (hc : 0 < c) (ht : c ≠ ∞) (hf : AEMeasurable (Function.uncurry F) (μ.prod ν))
    (gap : ∀ x ∈ E, c ≤ ∫⁻ w, F x w ∂ν)
    (perPole : ∀ w, (∫⁻ x, F x w ∂μ) ≤ A) (budget : A * ν univ ≤ p * c) : μ E ≤ p := by
  have sub : E ⊆ {x | c ≤ ∫⁻ w, F x w ∂ν} := fun x hx => gap x hx
  refine (measure_mono sub).trans
    ((meas_ge_le_lintegral_div hf.lintegral_prod_right hc.ne' ht).trans
      ((ENNReal.div_le_iff hc.ne' ht).mpr ?_))
  rw [lintegral_lintegral_swap hf]
  calc
    _ ≤ ∫⁻ _w, A ∂ν := lintegral_mono perPole
    _ ≤ p * c := by rw [lintegral_const]; exact budget

/-- The order of quantifiers is essential. The first level is chosen
before the grid size and the exceptional sets, hence before N. -/
theorem block_tail (μ : Measure X) (cost : ℕ → ℝ≥0∞) (finite : (∑' j, cost j) ≠ ∞)
    {ε : ℝ≥0∞} (pos : 0 < ε) :
    ∃ J : ℕ, ∀ (bound : ℕ → ℕ) (E : ℕ → ℕ → Set X) (p : ℕ → ℝ≥0∞),
      (∀ j, J ≤ j → (bound j : ℝ≥0∞) * p j ≤ cost j) →
      (∀ j, J ≤ j → ∀ k < bound j, μ (E j k) ≤ p j) →
      μ {x | ∃ j ≥ J, ∃ k < bound j, x ∈ E j k} < ε := by
  obtain ⟨J,hJ⟩ := ((ENNReal.tendsto_sum_nat_add cost finite).eventually
    (gt_mem_nhds pos)).exists
  refine ⟨J,?_⟩
  intro bound E p budget small
  let U (j : ℕ) := ⋃ k ∈ Finset.range (bound j), E j k
  have sub : {x | ∃ j ≥ J, ∃ k < bound j, x ∈ E j k} ⊆ ⋃ i, U (i + J) := by
    rintro x ⟨j,hj,k,hk,hx⟩
    refine mem_iUnion.mpr ⟨j - J,?_⟩
    rw [Nat.sub_add_cancel hj]
    exact mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr hk,hx⟩
  refine lt_of_le_of_lt ((measure_mono sub).trans ((measure_iUnion_le _).trans ?_)) hJ
  refine tsum_le_tsum fun i => ?_
  have hj : J ≤ i + J := by omega
  refine (measure_biUnion_finset_le _ _).trans (le_trans ?_ (budget _ hj))
  calc
    _ ≤ ∑ _k ∈ Finset.range (bound (i+J)), p (i+J) :=
      Finset.sum_le_sum fun k hk => small _ hj k (Finset.mem_range.mp hk)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

def envelope (C r : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (C * ((j:ℝ) + 1)^3 * Real.exp (-r * j))

/-- The two cubic factors count the possible grid positions and bound
N/m. The third is the loss in the angular estimate. -/
theorem envelope_finite (c : ℕ) {C r : ℝ} (hc : 0 ≤ C) (hr : 0 < r) :
    (∑' j, (blockLimit c j : ℝ≥0∞) *
      (envelope C r j * (4 * blockLimit c j))) ≠ ∞ := by
  let D : ℝ := 4 * (32 * (c:ℝ))^2 * C
  have hd : 0 ≤ D := by unfold D; positivity
  have e (j : ℕ) : (blockLimit c j : ℝ≥0∞) * (envelope C r j * (4 * blockLimit c j)) =
      ENNReal.ofReal (D * ((j:ℝ)+1)^9 * Real.exp (-r * j)) := by
    have eq : D * ((j:ℝ)+1)^9 * Real.exp (-r * j) =
        (blockLimit c j : ℝ) * ((C * ((j:ℝ)+1)^3 * Real.exp (-r * j)) *
          (4 * (blockLimit c j : ℝ))) := by
      unfold D blockLimit
      push_cast
      ring
    rw [eq,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
    simp [envelope]
  simp_rw [e]
  have h := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul 9 hr)
  have hs : Summable (fun j : ℕ => D * ((j:ℝ) + 1)^9 * Real.exp (-r * j)) := by
    refine (h.mul_left (D * Real.exp r)).congr fun j => ?_
    simp only [Nat.cast_add,Nat.cast_one]
    rw [show -r * (↑j + 1) = -r * ↑j + -r by ring,Real.exp_add]
    calc
      _ = D * ((j:ℝ)+1)^9 * Real.exp (-r * j) * (Real.exp r * Real.exp (-r)) := by ring
      _ = _ := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  exact ENNReal.ofReal_ne_top

/-- At fixed level and block, the two endpoint measures have total mass
at most 4N. One kernel dominates every comparison made at that level.
No measurability is imposed on the family G of available comparisons. -/
def Majorized (μ : Measure X) (ν : Measure W) (G : X → Set Comparison)
    (N c j k : ℕ) (A : ℝ≥0∞) : Prop :=
  ν univ ≤ 4 * (N : ℝ≥0∞) ∧
  ∃ F : X → W → ℝ≥0∞, AEMeasurable (Function.uncurry F) (μ.prod ν) ∧
    (∀ x, ∀ i ∈ G x, i.level = j →
      ENNReal.ofReal (i.cost (blockStart N c j k) (blockWidth N c j)) ≤ ∫⁻ w, F x w ∂ν) ∧
    ∀ w, (∫⁻ x, F x w ∂μ) ≤ A

/-- Final obstruction in Theorem 56. Once the angular estimates give a
uniform integrated envelope, almost every direction cannot cross the full
index range using only high levels. The level cutoff is uniform in N. -/
theorem block_cover_small (μ : Measure X) [SFinite μ] {c : ℕ} (hc : 0 < c)
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r) {ε : ℝ≥0∞} (pos : 0 < ε) :
    ∃ J : ℕ, ∀ (N : ℕ) (G : X → Set Comparison) (ν : ℕ → ℕ → Measure W),
      (∀ j, J ≤ j → ∀ k < blockLimit c j,
        blockStart N c j k + blockWidth N c j ≤ 2*N - 1 →
        Majorized μ (ν j k) G N c j k (envelope C r j)) →
      μ {x | Covers (G x) c J N} < ε := by
  obtain ⟨J,tail⟩ := block_tail μ _ (envelope_finite c hC hr) pos
  refine ⟨J,?_⟩
  intro N G ν bound
  let E (j k : ℕ) : Set X := {x | blockStart N c j k + blockWidth N c j ≤ 2*N - 1 ∧
    ∃ i ∈ G x, i.level = j ∧
    (blockWidth N c j : ℝ) ≤ i.cost (blockStart N c j k) (blockWidth N c j)}
  let p (j : ℕ) := envelope C r j * (4 * blockLimit c j)
  have small : μ {x | ∃ j ≥ J, ∃ k < blockLimit c j, x ∈ E j k} < ε := by
    refine tail (blockLimit c) E p (fun _ _ => le_rfl) ?_
    intro j hj k hk
    by_cases fit : blockStart N c j k + blockWidth N c j ≤ 2*N - 1
    case neg => simp [E,fit]
    obtain ⟨mass,F,hF,major,avg⟩ := bound j hj k hk fit
    have : IsFiniteMeasure (ν j k) :=
      ⟨mass.trans_lt (by finiteness)⟩
    have hm : 0 < (blockWidth N c j : ℝ≥0∞) := by
      exact_mod_cast (show 0 < blockWidth N c j from lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    refine block_mass hm (ENNReal.natCast_ne_top _) hF ?gap avg ?budget
    case budget =>
      have h : (N : ℝ≥0∞) ≤ (blockLimit c j : ℝ≥0∞) * (blockWidth N c j : ℝ≥0∞) := by
        exact_mod_cast grid_width N j hc
      calc
        _ ≤ envelope C r j * (4 * ((blockLimit c j : ℝ≥0∞) * blockWidth N c j)) :=
          mul_le_mul_of_nonneg_left (mass.trans (mul_le_mul_of_nonneg_left h zero_le)) zero_le
        _ = p j * blockWidth N c j := by simp only [p,mul_assoc]
    case gap =>
      rintro x ⟨_,i,hi,lev,charge⟩
      have q := (ENNReal.ofReal_le_ofReal charge).trans (major x i hi lev)
      simpa only [ENNReal.ofReal_natCast] using q
  exact (measure_mono (fun _ hx => crossing_block hc hx)).trans_lt small

/-- Two smoothed potentials use the same additive constant and pole
measure at each index, even though their two kernels may differ. -/
def KernelPair (x y : Sample) (ν : ℕ → Measure W) (d : ℝ) (F : W → ℝ≥0∞) : Prop :=
  ∃ f g : W → ℝ, (∀ n, Integrable f (ν n) ∧ Integrable g (ν n) ∧ ∃ a : ℝ,
    x.P n = a + (∫ w, f w ∂(ν n)) ∧ y.P n = a + (∫ w, g w ∂(ν n))) ∧
    ∀ w, ENNReal.ofReal (|f w - g w| / d) ≤ F w

theorem KernelPair.delta {x y : Sample} {ν : ℕ → Measure W} {d : ℝ} {F : W → ℝ≥0∞}
    (h : KernelPair x y ν d F) (hd : 0 < d) (s m : ℕ) :
    ENNReal.ofReal (|x.delta s m - y.delta s m| / d) ≤ ∫⁻ w, F w ∂(ν s + ν (s+m)) := by
  obtain ⟨f,g,rep,major⟩ := h
  have one (n : ℕ) : ENNReal.ofReal (|x.P n - y.P n| / d) ≤ ∫⁻ w, F w ∂(ν n) := by
    obtain ⟨fi,gi,a,hx,hy⟩ := rep n
    have eq : (x.P n - y.P n) / d = ∫ w, (f w - g w) / d ∂(ν n) := by
      rw [integral_div,integral_sub fi gi,hx,hy]
      ring
    rw [show |x.P n - y.P n| / d = |(x.P n - y.P n) / d| by
      rw [abs_div,abs_of_pos hd],eq,← Real.norm_eq_abs]
    refine (ENNReal.ofReal_le_of_le_toReal (norm_integral_le_lintegral_norm _)).trans ?_
    refine lintegral_mono fun w => ?_
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hd]
    exact major w
  rw [lintegral_add_measure]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_add_le.trans
    (add_le_add (one s) (one (s+m))))
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hd.le
  rw [show x.delta s m - y.delta s m = (x.P s - y.P s) - (x.P (s+m) - y.P (s+m)) by
    unfold Sample.delta; ring]
  exact abs_sub _ _

theorem Comparison.cost_le (i : Comparison) {ν : ℕ → Measure W} {F : W → ℝ≥0∞}
    (a : KernelPair i.first i.left ν i.gap F)
    (b : KernelPair i.right i.last ν i.gap F) (s m : ℕ) :
    ENNReal.ofReal (i.cost s m) ≤ ∫⁻ w, F w ∂(ν s + ν (s+m)) := by
  unfold Comparison.cost
  rcases le_total |i.first.delta s m - i.left.delta s m|
      |i.right.delta s m - i.last.delta s m| with h|h
  · rw [max_eq_right h]; exact b.delta i.pos s m
  · rw [max_eq_left h]; exact a.delta i.pos s m

/-- The angular estimates needed by the count argument. The pole
measures are fixed before any initial time or group is chosen. -/
def ComparisonControl (μ : Measure X) (M : X → ℕ → ℕ) (ν : ℕ → Measure W)
    (c : ℕ) (C r : ℝ) : Prop :=
  ∀ J : ℕ, ∃ (a N : ℕ) (G : X → Set Comparison),
      (∀ᵐ x ∂μ, M x a < N ∧
        (∀ n, a ≤ n → M x n < M x (n+1) → ∃ i ∈ G x, J ≤ i.level ∧
          i.first.count ≤ M x n ∧ M x (n+1) ≤ i.last.count) ∧
        ∀ S : Finset Comparison, (∀ i ∈ S, i ∈ G x ∧ J ≤ i.level) →
          ∀ j, (S.filter fun i => i.level = j).card ≤ c * (j+1)) ∧
      ∀ j, J ≤ j → ∃ F : X → W → ℝ≥0∞, Measurable (Function.uncurry F) ∧
        (∀ x, ∀ i ∈ G x, i.level = j →
          KernelPair i.first i.left ν i.gap (F x) ∧ KernelPair i.right i.last ν i.gap (F x)) ∧
        ∀ w, (∫⁻ x, F x w ∂μ) ≤ envelope C r j

/-- A common time and upper bound for the initial counts suffice.
The last time, the directions and all the comparisons may depend on x.
The envelope is shared by the two endpoint comparisons at each level. -/
theorem no_escape (μ : Measure X) [IsProbabilityMeasure μ]
    (M : X → ℕ → ℕ) (ν : ℕ → Measure W) (mass : ∀ n, ν n univ = (n : ℝ≥0∞))
    {c : ℕ} (hc : 0 < c) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (data : ComparisonControl μ M ν c C r) :
    ∀ᵐ x ∂μ, ∃ B, ∀ n, M x n ≤ B := by
  rw [ae_iff]
  by_contra h
  obtain ⟨J,small⟩ := block_cover_small (W := W) μ hc hC hr (pos_iff_ne_zero.mpr h)
  obtain ⟨a,N,G,step,major⟩ := data J
  let poles (j k : ℕ) := ν (blockStart N c j k) + ν (blockStart N c j k + blockWidth N c j)
  have cut : μ {x | Covers (G x) c J N} < μ {x | ¬ ∃ B, ∀ n, M x n ≤ B} := by
    refine small N G poles ?_
    intro j hj k _ fit
    obtain ⟨F,hF,rep,avg⟩ := major j hj
    refine ⟨?_,F,hF.aemeasurable,?_,avg⟩
    · unfold poles
      rw [add_apply,mass,mass]
      exact_mod_cast (show blockStart N c j k + (blockStart N c j k + blockWidth N c j) ≤ 4*N
        by omega)
    · intro x i hi hlev
      obtain ⟨l,r'⟩ := rep x i hi hlev
      exact i.cost_le l r' _ _
  apply (not_le_of_gt cut)
  apply measure_mono_ae
  filter_upwards [step] with x hx
  intro unbounded
  refine covers_of_unbounded ?_ hx.1 hx.2.1 hx.2.2
  intro t n
  by_contra! stays
  apply unbounded
  refine ⟨max t ((Finset.range n).sup (M x)),fun b => ?_⟩
  rcases le_or_gt n b with e|e
  · exact (stays b e).le.trans (le_max_left _ _)
  · exact (Finset.le_sup (f := M x) (Finset.mem_range.mpr e)).trans (le_max_right _ _)

/-- If every fixed potential has a finite limit, the threshold count
cannot stay bounded. Only indices B and B+1 enter the contradiction. -/
theorem threshold_overflow {P : ℕ → ℕ → ℝ} {M : ℕ → ℕ} {B : ℕ}
    (cut : ∀ n : ℕ, Threshold (P n) (n : ℝ) (M n)) (bd : ∀ n, M n ≤ B)
    (lim : ∀ k, ∃ a : ℝ, Tendsto (fun n => P n k) atTop (𝓝 a)) : False := by
  obtain ⟨a,ha⟩ := lim B
  obtain ⟨b,hb⟩ := lim (B+1)
  have big : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨n,lo,hi⟩ := (((ha.sub hb).eventually
    (gt_mem_nhds (show a - b < a - b + 1 by linarith))).and
    (big.eventually (eventually_gt_atTop (a - b + 1)))).exists
  have lt : P n B - P n (B+1) < a - b + 1 := lo
  have h : B+1 ≤ B := ((cut n B).mp (lt.trans hi).le).trans (bd n)
  omega

/-- Almost every line has finitely many zeros if its smoothed count
is controlled and infinitely many zeros would force finite limits. -/
theorem finite_lines {Z : Type*} {μ : Measure X} [IsProbabilityMeasure μ]
    (zeros : X → Set Z) (P : X → ℕ → ℕ → ℝ) (M : X → ℕ → ℕ)
    (ν : ℕ → Measure W) (mass : ∀ n, ν n univ = (n : ℝ≥0∞))
    {c : ℕ} (hc : 0 < c) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (data : ComparisonControl μ M ν c C r)
    (cut : ∀ᵐ x ∂μ, ∀ n : ℕ, Threshold (P x n) (n : ℝ) (M x n))
    (lim : ∀ᵐ x ∂μ, (zeros x).Infinite →
      ∀ k, ∃ a : ℝ, Tendsto (fun n => P x n k) atTop (𝓝 a)) :
    ∀ᵐ x ∂μ, (zeros x).Finite := by
  filter_upwards [no_escape μ M ν mass hc hC hr data,cut,lim] with x bounded hx hlim
  obtain ⟨B,hB⟩ := bounded
  by_contra infinite
  exact threshold_overflow hx hB (hlim infinite)

end Matheron.Contact
