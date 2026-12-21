import MovingZeros
import RankProducts
import RayPowers
import SlopePolynomial
import Mathlib.Analysis.PSeries

/-! The inputs to the projective construction for a genuine shifted
factor. Each rank may be witnessed on a different ray. -/
open Set Filter Metric Matheron.Contact
open scoped Topology
noncomputable section
namespace Matheron.Liu

variable {f : ℂ → ℂ}

theorem OrderedRoots.antitone (p : OrderedRoots f) : Antitone (fun i => ‖p.b i‖) := by
  intro i j ij
  by_cases zero : p.b j = 0
  · simp [zero]
  have pos := norm_pos_iff.mpr zero
  have cmp := (p.rank j _ (inv_pos.mpr pos)).mp (inv_mul_cancel₀ pos.ne').ge
  have h := (p.rank i _ (inv_pos.mpr pos)).mpr
    ((add_le_add_left (Nat.cast_le.mpr ij) 1).trans cmp)
  rwa [le_inv_mul_iff₀ pos,mul_one] at h

theorem Ray.unbounded_count (hf : Ray f) (inf : {w | f w = 0}.Infinite) (i : ℕ) :
    ∃ s : ℝ, (i:ℝ)+1 ≤ (closedCount f (Real.exp s) : ℝ) := by
  classical
  obtain ⟨S,sub,card⟩ := inf.exists_subset_card_eq (i+1)
  obtain ⟨R,bound⟩ := S.finite_toSet.isCompact.exists_bound_of_continuousOn
    (continuous_id.continuousOn)
  let r := max R 1
  obtain ⟨D,mem,eq⟩ := hf.occurrences r
  have incl : S ⊆ D.image Sigma.fst := by
    intro w hw
    have pos : 0 < mult f w := by
      by_contra! h
      have z := Nat.eq_zero_of_le_zero h
      rw [hf.mult_eq] at z
      have e := (ENat.toNat_eq_zero.mp z).resolve_right (hf.finite w)
      rcases analyticOrderAt_eq_zero.mp e with bad|nz
      · exact bad (hf.entire.analyticAt w)
      · exact nz (sub hw)
    exact Finset.mem_image.mpr ⟨⟨w,⟨0,pos⟩⟩,(mem _).mpr
      ((bound w hw).trans (le_max_left _ _)),rfl⟩
  have n : i+1 ≤ D.card := card.symm.le.trans
    ((Finset.card_le_card incl).trans Finset.card_image_le)
  refine ⟨Real.log r,?_⟩
  rw [Real.exp_log (show 0 < r from zero_lt_one.trans_le (le_max_right _ _)),← eq]
  exact_mod_cast n

theorem ordered_square_bound {seq : ℕ → ℂ} {B : ℝ}
    (rank : ∀ i : ℕ, ((i:ℝ)+1) * ‖seq i‖ ≤ B) :
    (∑' i, ‖seq i‖ ^ 2) ≤ ∑' i : ℕ, B^2 * (1 / ((i:ℝ)+1)^2) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  have s : Summable (fun i : ℕ => B^2 * (1 / ((i:ℝ)+1)^2)) := by
    simpa using ((summable_nat_add_iff 1).mpr h).mul_left (B^2)
  have le (i : ℕ) : ‖seq i‖^2 ≤ B^2 * (1 / ((i:ℝ)+1)^2) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← mul_pow,mul_comm]
    exact pow_le_pow_left₀ (by positivity) (rank i) _
  exact (Summable.of_nonneg_of_le (fun i => sq_nonneg _) le s).tsum_le_tsum le s

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => (E →L[ℝ] ℂ)

def chartRay (g : V → ℂ) (v l r : V) (z t : ℂ) := g (v + t • (l + z • r)) / g v

theorem FiniteType.ordered_bound {g : V → ℂ} (ht : FiniteType g)
    (an : AnalyticOnNhd ℂ g univ) (v l r : V) (nv : g v ≠ 0)
    (p : ∀ z, OrderedRoots (chartRay g v l r z))
    (cont : Continuous fun z => ‖(p z).b 0‖) (z : ℂ) :
    ∃ B, ∀ᶠ y in 𝓝 z, (∑' i, ‖(p y).b i‖ ^ 2) ≤ B := by
  let D := ‖l + z • r‖ + 1
  let M := ‖(p z).b 0‖ + 1
  obtain ⟨a,b,ha,hb,cnt⟩ := ht.shifted_growth an v nv (show 0 ≤ D by unfold D; positivity)
  have c : Continuous (fun y : ℂ => ‖l + y • r‖) := by fun_prop
  have hD : ∀ᶠ y in 𝓝 z, ‖l + y • r‖ < D := c.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  have hM : ∀ᶠ y in 𝓝 z, ‖(p y).b 0‖ < M := cont.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨∑' i : ℕ, (a*M+b)^2 * (1 / ((i:ℝ)+1)^2),?_⟩
  filter_upwards [hD,hM] with y hy hm
  apply ordered_square_bound
  intro i
  have low : 0 ≤ M := (norm_nonneg _).trans hm.le
  by_cases zero : (p y).b i = 0
  · rw [zero,norm_zero,mul_zero]
    positivity
  have pos := norm_pos_iff.mpr zero
  have cut := ((p y).rank i _ (inv_pos.mpr pos)).mp (inv_mul_cancel₀ pos.ne').ge
  have h := cut.trans (cnt _ (inv_pos.mpr pos) _ hy.le)
  have u := mul_le_mul_of_nonneg_right h pos.le
  rw [add_mul a,mul_assoc,inv_mul_cancel₀ pos.ne',mul_one] at u
  exact u.trans (add_le_add (mul_le_mul_of_nonneg_left
    (((p y).antitone (Nat.zero_le i)).trans hm.le) ha) le_rfl)

theorem FiniteType.reciprocal_products {g : V → ℂ} (ht : FiniteType g)
    (an : AnalyticOnNhd ℂ g univ) (v l r : V) (nv : g v ≠ 0)
    (large : ∀ i : ℕ, ∃ z s, (i:ℝ)+1 ≤
      (closedCount (chartRay g v l r z) (Real.exp s) : ℝ)) :
    ReciprocalProducts (fun z s => (closedCount (chartRay g v l r z) (Real.exp s) : ℝ)) := by
  have ray (z : ℂ) : Ray (chartRay g v l r z) := ht.shifted_ray an v (l + z • r) nv
  have cont : Continuous (Function.uncurry (chartRay g v l r)) := by
    have cg : Continuous g := continuous_iff_continuousAt.mpr fun x =>
      (an x (mem_univ _)).continuousAt
    unfold Function.uncurry chartRay
    fun_prop
  let p := fun z => (ray z).ordered_roots.some
  have c := ordered_continuous ray cont p
  refine ranked_products (fun z => (p z).b) (fun z i s => (p z).rank i _ (Real.exp_pos s))
    (fun z => (p z).antitone) c ?_ (fun z => (p z).sq)
    (ht.ordered_bound an v l r nv p (c 0)) ?_
  · intro i
    obtain ⟨z,s,hs⟩ := large i
    have cut := ((p z).rank i _ (Real.exp_pos s)).mpr hs
    refine ⟨z,fun h => ?_⟩
    norm_num [h] at cut
  · intro d hd
    obtain ⟨q,deg,val⟩ := ht.power_polynomial an v l r nv d hd
    exact ⟨q,deg,fun z => (val z).trans ((p z).powers d hd).symm⟩

end Matheron.Liu
