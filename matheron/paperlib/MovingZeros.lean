import RootRanks
import QuotientCircle
import TauCeti.Analysis.Complex.Conformal.Rouche
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Continuity of the ordered reciprocal moduli, without continuous
labels for the individual zeros. Rouché is applied only on circles
with zero-free boundary. An absent reciprocal has modulus zero. -/
open Set Metric Filter
open scoped Topology
noncomputable section
namespace Matheron.Liu

theorem Ray.closedCount_eq {f : ℂ → ℂ} (hf : Ray f)
    {R : ℝ} (nz : ∀ z ∈ sphere (0 : ℂ) R, f z ≠ 0) :
    closedCount f R = ((∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt f z : ℕ) : ℤ) := by
  classical
  have ha : AnalyticOnNhd ℂ f (closedBall 0 R) := fun z _ => hf.entire.analyticAt z
  let D := MeromorphicOn.divisor f (closedBall 0 R)
  let S := (D.finiteSupport (isCompact_closedBall _ _)).toFinset
  have mem (z : ℂ) : z ∈ S ↔ D z ≠ 0 := by simp [S,Function.mem_support]
  have sub : (S : Set ℂ) ⊆ ball (0 : ℂ) R := by
    intro z hz
    have ne := (mem z).mp hz
    have cl := D.supportWithinDomain (show z ∈ Function.support D from ne)
    refine lt_of_le_of_ne (mem_closedBall.mp cl) fun e => ne ?_
    unfold D
    rw [ha.meromorphicOn.divisor_eq_analyticOrderNatAt (hf.entire.analyticAt z) cl]
    simp [analyticOrderNatAt,analyticOrderAt_eq_zero.mpr (Or.inr (nz z (mem_sphere.mpr e)))]
  have h₁ : closedCount f R = ∑ z ∈ S, D z :=
    finsum_eq_finsetSum_of_support_subset D (fun z hz => (mem z).mpr hz)
  have h₂ : (∑ᶠ z ∈ ball (0 : ℂ) R, analyticOrderNatAt f z) =
      ∑ z ∈ S, analyticOrderNatAt f z := by
    refine finsum_mem_eq_sum_of_subset _ (fun z hz => ?_) sub
    obtain ⟨hb,hn⟩ := hz
    apply (mem z).mpr
    unfold D
    rw [ha.meromorphicOn.divisor_eq_analyticOrderNatAt (hf.entire.analyticAt z)
      (ball_subset_closedBall hb)]
    simpa only [ne_eq,Nat.cast_eq_zero] using (show analyticOrderNatAt f z ≠ 0 from hn)
  rw [h₁,h₂,Nat.cast_sum]
  exact Finset.sum_congr rfl fun z hz => ha.meromorphicOn.divisor_eq_analyticOrderNatAt
    (hf.entire.analyticAt z) (ball_subset_closedBall (sub hz))

variable {F : ℂ → ℂ → ℂ}

theorem closedCount_local (ray : ∀ x, Ray (F x)) (cont : Continuous (Function.uncurry F))
    (x : ℂ) (R : ℝ) (nz : ∀ z ∈ sphere (0 : ℂ) R, F x z ≠ 0) :
    ∀ᶠ y in 𝓝 x, closedCount (F y) R = closedCount (F x) R := by
  have near : ∀ᶠ y in 𝓝 x, ∀ z ∈ sphere (0 : ℂ) R, ‖F x z - F y z‖ < ‖F x z‖ := by
    apply tube_eventually (isCompact_sphere _ _)
      (p := fun p => ‖F x p.2 - F p.1 p.2‖ < ‖F x p.2‖)
    intro z hz
    have c := cont.comp (continuous_const.prodMk continuous_snd :
        Continuous (fun p : ℂ × ℂ => (x,p.2)))
    exact (isOpen_lt (c.sub cont).norm c.norm).mem_nhds
      (by simpa [Function.comp_def,Function.uncurry] using norm_pos_iff.mpr (nz z hz))
  filter_upwards [near] with y hy
  have ny : ∀ z ∈ sphere (0 : ℂ) R, F y z ≠ 0 := by
    intro z hz h
    have e := hy z hz
    simp [h] at e
  rw [(ray y).closedCount_eq ny,(ray x).closedCount_eq nz]
  exact congrArg Nat.cast (TauCeti.rouche (fun z _ => (ray x).entire.analyticAt z)
    (fun z _ => (ray y).entire.analyticAt z) hy).symm

theorem continuous_of_dense_thresholds (R : ℂ → ℝ)
    (h : ∀ z, Dense {a : ℝ | ∀ᶠ y in 𝓝 z, (a ≤ R y ↔ a ≤ R z)}) :
    Continuous R := by
  rw [continuous_iff_continuousAt]
  intro z
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · obtain ⟨c,ok,ac,cz⟩ := (h z).exists_between ha
    filter_upwards [ok] with y hy
    exact ac.trans_le (hy.mpr cz.le)
  · obtain ⟨c,ok,zc,cb⟩ := (h z).exists_between hb
    filter_upwards [ok] with y hy
    exact (lt_of_not_ge (fun e => zc.not_ge (hy.mp e))).trans cb

theorem ordered_continuous (ray : ∀ x, Ray (F x)) (cont : Continuous (Function.uncurry F))
    (p : ∀ x, OrderedRoots (F x)) (i : ℕ) : Continuous (fun x => ‖(p x).b i‖) := by
  apply continuous_of_dense_thresholds
  intro z
  have ct : {w | F z w = 0}.Countable := by
    have an := Complex.analyticOnNhd_univ_iff_differentiable.mpr (ray z).entire
    rcases an.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with e|e
    · exact False.elim (one_ne_zero ((ray z).at_zero.symm.trans (e (mem_univ 0))))
    have hc : {w | F z w = 0}ᶜ ∈ codiscrete ℂ := e
    exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (compl_mem_codiscrete_iff.mp hc).2
  apply ((ct.image (fun w : ℂ => ‖w‖⁻¹)).dense_compl ℝ).mono
  intro a ha
  by_cases pos : 0 < a
  case neg =>
    exact Eventually.of_forall fun _ => iff_of_true ((le_of_not_gt pos).trans (norm_nonneg _))
      ((le_of_not_gt pos).trans (norm_nonneg _))
  have free : ∀ w ∈ sphere (0:ℂ) a⁻¹, F z w ≠ 0 := by
    intro w hw h
    exact ha ⟨w,h,by simp only [mem_sphere_zero_iff_norm.mp hw,inv_inv]⟩
  filter_upwards [closedCount_local ray cont z _ free] with y hy
  have cut (x : ℂ) : a ≤ ‖(p x).b i‖ ↔ (i:ℝ)+1 ≤ (closedCount (F x) a⁻¹ : ℝ) := by
    rw [← (p x).rank i _ (inv_pos.mpr pos),le_inv_mul_iff₀ pos,mul_one]
  exact (cut y).trans (by rw [hy,cut])

end Matheron.Liu
