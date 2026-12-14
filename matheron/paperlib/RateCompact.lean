import ScaleMeans
import TauCeti.Topology.ContinuousMap.Ascoli

open Filter Set Metric MeasureTheory
open scoped Topology NNReal RealInnerProductSpace
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {F : C(E,ℝ)} {R : ℝ≥0}

theorem GradientIn.lipschitz (h : GradientIn K F) (hK : Body K) :
    ∃ R : ℝ≥0, LipschitzWith R F := by
  obtain ⟨R,lip⟩ := (h.rescale 0 (t := fun _ => 1) (fun _ => one_pos)).lipschitz hK
  refine ⟨R,lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_⟩
  simpa [Matheron.rescale,Real.dist_eq] using (lip 0).dist_le_mul x y

namespace Scales

@[simp] theorem rate_zero (s : Scales) (F : C(E,ℝ)) : s.rate F 0 = 0 := by
  simp [rate_apply, const]

theorem norm_step (lip : LipschitzWith R F) (x : E) {t : ℝ} (ht : 0 < t) :
    ‖(F (t • x) - F 0) / t‖ ≤ R * ‖x‖ := by
  rw [norm_div,Real.norm_of_nonneg ht.le,div_le_iff₀ ht,← dist_eq_norm]
  have b := lip.dist_le_mul (t • x) 0
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg ht.le] at b
  exact b.trans_eq (by ring)

theorem rate_lipschitz (s : Scales) (lip : LipschitzWith R F) :
    LipschitzWith R (s.rate F) := by
  have b (x y : E) : s.rate F x - s.rate F y ≤ R * dist x y := by
    rw [rate_apply,rate_apply,← s.sub,← s.const (R * dist x y)]
    apply s.mono
    intro i _
    have ht := s.pos i
    rw [← sub_div,sub_sub_sub_cancel_right,div_le_iff₀ ht]
    have h := lip.dist_le_mul (s.t i • x) (s.t i • y)
    rw [Real.dist_eq,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg ht.le] at h
    rw [dist_eq_norm]
    exact (le_abs_self _).trans (h.trans_eq (by ring))
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  have rev := b y x
  rw [dist_comm] at rev
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨by linarith,b x y⟩

/-- A common subsequence on the entire real space, including unbounded rays. -/
theorem extract [FiniteDimensional ℝ E] (s : ℕ → Scales) (lip : LipschitzWith R F) :
    ∃ (a : C(E,ℝ)) (k : ℕ → ℕ), StrictMono k ∧ LipschitzWith R a ∧
      ∀ x, Tendsto (fun n => (s (k n)).rate F x) atTop (𝓝 (a x)) := by
  have h := TauCeti.isCompact_setOf_lipschitzWith_apply_eq R (0 : E) (0 : ℝ)
  obtain ⟨a,ha,k,hk,hlim⟩ := h.tendsto_subseq (x := fun n => (s n).rate F)
    (fun n => ⟨(s n).rate_lipschitz lip,rate_zero _ _⟩)
  exact ⟨a,k,hk,ha.1,fun x => ((continuous_eval_const x).tendsto a).comp hlim⟩

end Scales
end Matheron
