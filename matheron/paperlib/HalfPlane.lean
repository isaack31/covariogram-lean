import HadamardSplit

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

/-! Flip one of each pair of opposite zeros into the left half-plane.
The maximum principle is applied on half-disks before taking any limit. -/

def UnitRight (f : ℂ → ℂ) : Prop := ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ 1

theorem flip_linear {h : ℂ → ℂ} (hd : Differentiable ℂ h) (c : ℂ)
    (bound : UnitRight (fun z => (1 - c*z) * h z)) :
    UnitRight (fun z => (1 + conj c*z) * h z) := by
  by_cases hc : c = 0
  · simpa [hc] using bound
  let g := fun z : ℂ => (1 + conj c*z) * h z
  have gd : Differentiable ℂ g := by unfold g; fun_prop
  intro x hx
  change ‖g x‖ ≤ 1
  apply le_of_forall_gt_imp_ge_of_dense
  intro C hC
  have hpos : 0 < C - 1 := by linarith
  have hcn := norm_pos_iff.mpr hc
  let R := max (‖x‖+1) ((C+1)/((C-1)*‖c‖))
  have hr : 0 < R := lt_of_lt_of_le (by positivity : 0 < ‖x‖ + 1) (le_max_left _ _)
  let U := {z : ℂ | 0 ≤ z.re}
  have closed : IsClosed U := isClosed_le continuous_const Complex.continuous_re
  have sub : closedBall (0 : ℂ) R ∩ U ⊆ closedBall (0 : ℂ) R := inter_subset_left
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_closedBall.subset sub)
    gd.diffContOnCl ?_ (subset_closure ⟨?_, hx⟩)
  · intro z hz
    rcases frontier_inter_subset _ _ hz with ⟨a,b⟩|⟨_,b⟩
    · rw [closed.closure_eq] at b
      rw [frontier_closedBall _ hr.ne', mem_sphere, dist_zero_right] at a
      have aux : C + 1 ≤ ‖z‖ * ((C-1)*‖c‖) := by
        rw [a]
        exact (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
      have low : ‖c‖ * ‖z‖ - 1 ≤ ‖1-c*z‖ := by
        have l := norm_sub_norm_le (c*z) 1
        rwa [norm_mul, norm_one, norm_sub_rev] at l
      have up : ‖1 + conj c * z‖ ≤ C * ‖1-c*z‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_mul, Complex.norm_conj]
        nlinarith only [aux, mul_le_mul_of_nonneg_left low (show 0 ≤ C by linarith)]
      unfold g
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right up (norm_nonneg _)).trans ?_
      rw [mul_assoc, ← norm_mul]
      exact mul_le_of_le_one_right (by linarith) (bound z b)
    · have eq : 0 = z.re := frontier_le_subset_eq continuous_const Complex.continuous_re b
      have cz : conj z = -z := by apply Complex.ext <;> simp [← eq]
      have nn : ‖1 + conj c*z‖ = ‖1-c*z‖ := by
        rw [← Complex.norm_conj (1-c*z), map_sub, map_one, map_mul, cz, mul_neg, sub_neg_eq_add]
      unfold g
      rw [norm_mul, nn, ← norm_mul]
      exact (bound z eq.le).trans hC.le
  · rw [mem_closedBall, dist_zero_right]
    exact (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)

def oriented (c : ℂ) := if 0 ≤ c.re then c else -c

def pairBase (c z : ℂ) := (1-c*z)*(1+c*z)
def pairFlip (c z : ℂ) := (1+conj (oriented c)*z)*(1+oriented c*z)

theorem flip_pair {h : ℂ → ℂ} (hd : Differentiable ℂ h) (c : ℂ)
    (bound : UnitRight (fun z => pairBase c z * h z)) :
    UnitRight (fun z => pairFlip c z * h z) := by
  have same (z : ℂ) : pairBase c z = (1-oriented c*z)*(1+oriented c*z) := by
    unfold pairBase oriented
    split <;> ring
  simp only [same, pairFlip, mul_assoc] at bound ⊢
  exact flip_linear (h := fun z => (1+oriented c*z)*h z) (by fun_prop) _ bound

theorem flip_finset {ι : Type} (s : Finset ι) (c : ι → ℂ) (m : ι → ℕ)
    {h : ℂ → ℂ} (hd : Differentiable ℂ h)
    (bound : UnitRight (fun z => (∏ i ∈ s, pairBase (c i) z ^ m i) * h z)) :
    UnitRight (fun z => (∏ i ∈ s, pairFlip (c i) z ^ m i) * h z) := by
  classical
  have power (b : ℂ) (k : ℕ) {f : ℂ → ℂ} (df : Differentiable ℂ f)
      (bb : UnitRight (fun z => pairBase b z ^ k * f z)) :
      UnitRight (fun z => pairFlip b z ^ k * f z) := by
    induction k generalizing f with
    | zero => simpa using bb
    | succ k ih =>
      simp only [pow_succ', mul_assoc] at bb ⊢
      apply flip_pair (h := fun z => pairFlip b z ^ k * f z) (by unfold pairFlip; fun_prop)
      simp only [mul_left_comm (pairBase b _)] at bb ⊢
      exact ih (f := fun z => pairBase b z * f z) (by unfold pairBase; fun_prop) bb
  induction s using Finset.induction_on generalizing h with
  | empty => simpa using bound
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, mul_assoc] at bound ⊢
    apply power (c i) (m i) (f := fun z => (∏ j ∈ s, pairFlip (c j) z ^ m j) * h z)
      (by unfold pairFlip; fun_prop)
    simp only [mul_left_comm (pairBase (c i) _ ^ m i)] at bound ⊢
    exact ih (h := fun z => pairBase (c i) z ^ m i * h z) (by unfold pairBase; fun_prop) bound

end Matheron.Liu
