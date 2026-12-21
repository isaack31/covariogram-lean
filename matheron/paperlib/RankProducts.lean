import SubsetSelection
import PowerTests
import NewtonSlopes

/-! The maximum among all k-fold reciprocal products is attained
on the initial segment. The other products are used to form power
sums and need no continuous choice of labels. -/
open Set Filter Matheron.Contact
open scoped Topology
noncomputable section
namespace Matheron.Liu

theorem ranked_products {N : ℂ → ℝ → ℝ} (b : ℂ → ℕ → ℂ)
    (rank : ∀ z i s, 1 ≤ Real.exp s * ‖b z i‖ ↔ (i:ℝ)+1 ≤ N z s)
    (order : ∀ z, Antitone (fun i => ‖b z i‖))
    (cont : ∀ i, Continuous (fun z => ‖b z i‖))
    (has : ∀ i, ∃ z, b z i ≠ 0)
    (sq : ∀ z, Summable (fun i => ‖b z i‖ ^ 2))
    (localSum : ∀ z, ∃ B, ∀ᶠ y in 𝓝 z, (∑' i, ‖b y i‖ ^ 2) ≤ B)
    (moment : ∀ d : ℕ, 2 ≤ d → ∃ q : Polynomial ℂ, q.natDegree ≤ d ∧
      ∀ z, q.eval z = ∑' i, b z i ^ d) : ReciprocalProducts N := by
  refine ⟨fun z i => ‖b z i‖,fun _ _ => norm_nonneg _,rank,fun k => ?_⟩
  let e := enumSelections
  let v (z : ℂ) (i : ℕ) := selection (b z) k (e i)
  refine ⟨⟨v,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact continuous_finsetProd _ fun i _ => cont i
  · obtain ⟨z,hz⟩ := has k
    exact ⟨z,Finset.prod_pos fun i hi => (norm_pos_iff.mpr hz).trans_le
      (order z (Finset.mem_range.mp hi).le)⟩
  · intro z i
    by_cases h : (e i).card = k
    · simp only [v,selection,h,ite_true,norm_prod]
      exact prod_le_initial _ (fun j => norm_nonneg (b z j)) (order z) _ h
    · simp only [v,selection,h,ite_false,norm_zero]
      exact Finset.prod_nonneg fun _ _ => norm_nonneg _
  · intro z _
    obtain ⟨i,hi⟩ := e.surjective (Finset.range k)
    exact ⟨i,by simp [v,hi,selection,norm_prod]⟩
  · intro z
    exact (selection_square k (sq z)).1.comp_injective e.injective
  · intro z
    obtain ⟨B,hB⟩ := localSum z
    refine ⟨Real.exp B,?_⟩
    filter_upwards [hB] with y hy
    exact (e.tsum_eq (fun s => ‖selection (b y) k s‖ ^ 2)).le.trans
      ((selection_square k (sq y)).2.trans (Real.exp_le_exp.mpr hy))
  · intro d hd
    obtain ⟨q,deg,eq⟩ := newton_slopes sq moment d hd k
    exact ⟨q,deg,fun z => (eq z).trans (e.tsum_eq (fun s => selection (b z) k s ^ d)).symm⟩

end Matheron.Liu
