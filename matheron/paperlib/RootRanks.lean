import FiniteRanks
import InfiniteNewton
import LogProduct
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Label all zeros by occurrences, with repetitions up to the
analytic order. Rank them on closed disks and pad the reciprocal
sequence with zeros. No continuity of a choice of labels is used. -/
open Set Metric
open scoped Classical
noncomputable section
namespace Matheron.Liu

abbrev Occ (m : ℂ → ℕ) := Σ z : ℂ, Fin (m z)

variable {m : ℂ → ℕ} {e : Occ m → ℕ}

def inverses (e : Occ m → ℕ) (i : ℕ) : ℂ :=
  if h : ∃ x, e x = i then (h.choose.1)⁻¹ else 0

theorem inverses_apply (he : Function.Injective e) (x : Occ m) :
    inverses e (e x) = x.1⁻¹ := by
  have h : ∃ y, e y = e x := ⟨x,rfl⟩
  rw [inverses,dite_eq_left h,he h.choose_spec]

theorem inverses_out {i : ℕ} (hi : i ∉ range e) : inverses e i = 0 := by
  unfold inverses
  exact dite_eq_right (show ¬ ∃ x, e x = i from hi)

theorem inverses_square (he : Function.Injective e) (hs : SquareSum m) :
    Summable (fun i => ‖inverses e i‖ ^ 2) := by
  apply (he.summable_iff (f := fun i => ‖inverses e i‖ ^ 2)
    (fun i hi => by simp [inverses_out hi])).mp
  simp only [Function.comp_def,inverses_apply he]
  apply (summable_sigma_of_nonneg (fun x : Occ m => sq_nonneg ‖x.1⁻¹‖)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  simpa only [SquareSum,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    using hs

theorem inverses_moment (he : Function.Injective e) (hs : SquareSum m) {d : ℕ} (hd : 2 ≤ d) :
    (∑' i, inverses e i ^ d) = powerMoment m d := by
  have sm : Summable (fun i => inverses e i ^ d) := by
    apply Summable.of_norm
    simpa only [norm_pow] using Contact.powers_summable (inverses_square he hs) hd
  have supp : Function.support (fun i => inverses e i ^ d) ⊆ range e := by
    intro i hi
    by_contra hn
    exact hi (by simp only [inverses_out hn,zero_pow (show d ≠ 0 by omega)])
  rw [← he.tsum_eq supp]
  have s := sm.comp_injective he
  rw [show (∑' x : Occ m, inverses e (e x) ^ d) = _ from s.tsum_sigma]
  simp only [inverses_apply he,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,powerMoment,Function.comp_def]

def closedCount (f : ℂ → ℂ) (R : ℝ) : ℤ :=
  ∑ᶠ z, MeromorphicOn.divisor f (closedBall 0 R) z

variable {f : ℂ → ℂ}

theorem Ray.occurrences (hf : Ray f) (R : ℝ) :
    ∃ S : Finset (Occ (mult f)), (∀ x, x ∈ S ↔ ‖x.1‖ ≤ R) ∧
      (S.card:ℤ) = closedCount f R := by
  let D := MeromorphicOn.divisor f (closedBall 0 R)
  let s := (D.finiteSupport (isCompact_closedBall _ _)).toFinset
  have ha : AnalyticOnNhd ℂ f (closedBall 0 R) := fun z _ => hf.entire.analyticAt z
  have eq (z : ℂ) (hz : z ∈ closedBall (0:ℂ) R) : D z = (mult f z:ℤ) := by
    rw [hf.mult_eq]
    exact ha.meromorphicOn.divisor_eq_analyticOrderNatAt (hf.entire.analyticAt z) hz
  have mem (z : ℂ) : z ∈ s ↔ D z ≠ 0 := by simp [s,Function.mem_support]
  refine ⟨s.sigma (fun z => Finset.univ : (z : ℂ) → Finset (Fin (mult f z))),?_,?_⟩
  · intro x
    rw [Finset.mem_sigma]
    constructor
    · intro h
      exact mem_closedBall_zero_iff.mp
        (D.supportWithinDomain (show x.1 ∈ Function.support D from (mem _).mp h.1))
    · intro h
      have nz : 0 < mult f x.1 := x.2.pos
      refine ⟨(mem _).mpr ?_,Finset.mem_univ _⟩
      rw [eq _ (mem_closedBall_zero_iff.mpr h)]
      exact_mod_cast nz.ne'
  · rw [closedCount,finsum_eq_finsetSum_of_support_subset D
      (s := s) (fun z hz => (mem z).mpr hz),Finset.card_sigma,Nat.cast_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    have h := D.supportWithinDomain (show z ∈ Function.support D from (mem _).mp hz)
    rw [eq _ h,Finset.card_univ,Fintype.card_fin]

structure OrderedRoots (f : ℂ → ℂ) where
  b : ℕ → ℂ
  sq : Summable (fun i => ‖b i‖ ^ 2)
  rank : ∀ i (R : ℝ), 0 < R →
    (1 ≤ R * ‖b i‖ ↔ (i:ℝ)+1 ≤ (closedCount f R : ℝ))
  powers : ∀ d : ℕ, 2 ≤ d → (∑' i, b i ^ d) = powerMoment (mult f) d

theorem Ray.ordered_roots (hf : Ray f) : Nonempty (OrderedRoots f) := by
  choose D mem card using hf.occurrences
  have fin (R : ℝ) : {x : Occ (mult f) | ‖x.1‖ ≤ R}.Finite :=
    (D R).finite_toSet.subset fun x hx => (mem R x).mpr hx
  obtain ⟨e,he,img⟩ := Contact.finite_rank (fun x : Occ (mult f) => ‖x.1‖) fin
  refine ⟨⟨inverses e,inverses_square he hf.sums,?_,fun _ => inverses_moment he hf.sums⟩⟩
  intro i R hr
  have eq : (fin R).toFinset = D R := by ext x; simp [mem R x]
  have order := img R
  rw [eq] at order
  have cut : (i:ℝ)+1 ≤ (closedCount f R:ℝ) ↔ i ∈ (D R).image e := by
    rw [order,Finset.mem_range,← card,Nat.lt_iff_add_one_le]
    norm_cast
  rw [cut]
  by_cases h : i ∈ range e
  · obtain ⟨x,rfl⟩ := h
    have nz : x.1 ≠ 0 := by
      intro hx
      have pos : 0 < mult f x.1 := x.2.pos
      rw [hf.mult_eq,hx,analyticOrderAt_eq_zero.mpr (Or.inr (by rw [hf.at_zero]; simp))] at pos
      simp at pos
    rw [inverses_apply he,norm_inv,← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr nz),
      one_mul,← mem]
    exact ⟨fun hx => Finset.mem_image_of_mem e hx,fun hi => by
      obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp hi
      exact he hyx ▸ hy⟩
  · have no : i ∉ (D R).image e := fun hi =>
      h (by obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hi; exact ⟨x,hx⟩)
    simp [inverses_out h,no]

end Matheron.Liu
