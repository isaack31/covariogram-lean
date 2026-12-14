import RegularMoments

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

/-- Linear counting bound, stated on arbitrary finite subcollections,
so later estimates do not require choosing an enumeration of the zeros. -/
def Counts (m : ℂ → ℕ) (B : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ s : Finset ℂ, (∀ a ∈ s, ‖a‖ ≤ r) →
    ∑ a ∈ s, (m a : ℝ) ≤ B*r

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
local notation "V" => E →L[ℝ] ℂ

theorem ray_counts (hK : Body K) {R : ℝ} (hr : 0 ≤ R) (bd : ∀ x ∈ K, ‖x‖ ≤ R)
    {v : V} {D : ℝ} (hv : ‖v‖ ≤ D) {m : ℂ → ℕ} (hm : ∀ a, m a ≤ mult (ray K v) a) :
    Counts m (2*R*D/Real.log 2) := by
  classical
  intro r pr s hs
  let d := MeromorphicOn.divisor (ray K v) (closedBall 0 r)
  have f : AnalyticOnNhd ℂ (ray K v) (closedBall 0 r) :=
    fun z _ => (ray_valid hK v).entire.analyticAt z
  have g : AnalyticOnNhd ℂ (ray K v) univ :=
    fun z _ => (ray_valid hK v).entire.analyticAt z
  have nn : 0 ≤ d := MeromorphicOn.AnalyticOnNhd.divisor_nonneg f
  let t := s ∪ (d.finiteSupport (isCompact_closedBall _ _)).toFinset
  have h : (∑ a ∈ s, (m a : ℤ)) ≤ ∑ᶠ a, d a := by
    rw [finsum_eq_sum_of_support_subset _ (s := t)
      (fun a ha => Finset.mem_union.mpr (Or.inr ((Set.Finite.mem_toFinset _).mpr ha)))]
    refine (Finset.sum_le_sum (g := fun a => d a) ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left) (fun i _ _ => nn i))
    intro a ha
    have mem : a ∈ closedBall (0:ℂ) r := by simpa using hs a ha
    have e : MeromorphicOn.divisor (ray K v) univ a = d a := by
      rw [MeromorphicOn.divisor_apply g.meromorphicOn (mem_univ _),
        show d a = _ from MeromorphicOn.divisor_apply f.meromorphicOn mem]
    have q := hm a
    rw [mult, e] at q
    exact (Int.ofNat_le.mpr q).trans_eq (Int.toNat_of_nonneg (nn a))
  have lift : ∑ a ∈ s, (m a : ℝ) ≤ ((∑ᶠ a, d a : ℤ) : ℝ) := by exact_mod_cast h
  refine lift.trans ((ray_count hK v hr bd pr).trans ?_)
  rw [div_mul_eq_mul_div]
  have log : 0 < Real.log 2 := Real.log_pos (by norm_num)
  gcongr

variable {m : ℂ → ℕ} {B : ℝ}

theorem Counts.lower (hc : Counts m B) (a : ℂ) (ha : m a ≠ 0) (hz : a ≠ 0) :
    1 ≤ B*‖a‖ := by
  have h := hc ‖a‖ (norm_pos_iff.mpr hz) {a} (by simp)
  have e : 1 ≤ (m a : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha
  simpa using e.trans (by simpa using h : (m a : ℝ) ≤ B*‖a‖)

end Matheron.Liu
