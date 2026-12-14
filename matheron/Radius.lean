import Bodies
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
variable {K : Set E}

/-- Radius of the largest inscribed closed ball. The next two lemmas prove
attainment and the universal upper bound, not just a supremum convention. -/
def inradius (K : Set E) : ℝ := sSup ((fun c => infDist c Kᶜ) '' K)

theorem Body.outside (h : Body K) : Kᶜ.Nonempty := by
  by_contra hn
  apply h.compact.ne_univ
  exact eq_univ_of_forall (fun x => by by_contra hx; exact hn ⟨x, hx⟩)

theorem Body.le_inradius (h : Body K) {c : E} {r : ℝ}
    (hr : 0 ≤ r) (sub : closedBall c r ⊆ K) : r ≤ inradius K := by
  have hc := sub (mem_closedBall_self hr)
  have ih : r ≤ infDist c Kᶜ := by
    apply (le_infDist h.outside).mpr
    intro x hx
    by_contra! hlt
    exact hx (sub (mem_closedBall'.mpr hlt.le))
  exact ih.trans (le_csSup (h.compact.bddAbove_image (continuous_infDist_pt (s := Kᶜ)).continuousOn)
    ⟨c, hc, rfl⟩)

theorem Body.inball (h : Body K) : 0 < inradius K ∧ ∃ c, closedBall c (inradius K) ⊆ K := by
  obtain ⟨x, hx⟩ := h.full
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have pos := hr.trans_le (h.le_inradius hr.le hsub)
  obtain ⟨c, _, eq⟩ := h.compact.exists_sSup_image_eq (h.full.mono interior_subset)
    (continuous_infDist_pt (s := Kᶜ)).continuousOn
  refine ⟨pos, c, ?_⟩
  rw [← closure_ball c pos.ne']
  apply closure_minimal _ h.compact.isClosed
  rw [show inradius K = infDist c Kᶜ from eq]
  exact ball_infDist_compl_subset

end Matheron
