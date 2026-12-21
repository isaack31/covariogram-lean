import RowLimit

/-! A polynomial dependence in one variable survives taking the first
contact limit in the other one. No nonvanishing condition is required
at the horizontal parameter where the identity is finally evaluated. -/
open Set Filter Polynomial Metric
open scoped Topology
noncomputable section
namespace Matheron.Boundary

theorem divide_rows {F M : ℝ → ℂ → ℂ → ℂ} {H : ℝ → ℂ → ℂ → ℂ} {Z : ℂ → ℂ → ℂ}
    {d : ℕ} (rows : ∀ t z, ∃ p : ℂ[X], p.natDegree ≤ d ∧ ∀ s, F t s z = p.eval s)
    (an : ∀ t s, Differentiable ℂ (F t s))
    (c : ∀ s, Continuous (fun p : ℝ × ℂ => H p.1 s p.2))
    (a : ∀ s, AnalyticOnNhd ℂ (H 0 s) univ)
    (reg : ContinuousAt (fun s => H 0 s 0) 0) (nz : H 0 0 0 ≠ 0)
    (prod : ∀ᶠ t : ℝ in atTop, ∀ s z, M t s z = H t⁻¹ s z * F t s z)
    (bd : ∀ s w : ℂ, ∀ r : ℝ, 0 < r → ∃ B, ∀ z ∈ sphere w r, ∀ t, ‖M t s z‖ ≤ B)
    (lim : ∀ s z, Tendsto (fun t => M t s z) atTop (𝓝 (Z s z))) :
    ∃ P : ℂ → ℂ[X], (∀ z, (P z).natDegree ≤ d) ∧
      (∀ j, Differentiable ℂ (fun z => (P z).coeff j)) ∧
      ∀ s z, Tendsto (fun t => F t s z) atTop (𝓝 ((P z).eval s)) ∧
        Z s z = H 0 s z * (P z).eval s := by
  let S := {s | H 0 s 0 ≠ 0}
  have inf : S.Infinite := infinite_of_mem_nhds 0 (reg.eventually_ne nz)
  have pick (s) (hs : s ∈ S) : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ z, Tendsto (fun t => F t s z) atTop (𝓝 (f z)) := by
    obtain ⟨f,_,af,hf⟩ := entire_quotient_limit (M := fun t => M t s) (F := fun t => F t s)
      (Z := Z s) (H := fun p => H p.1 s p.2) tendsto_inv_atTop_zero (c s) (a s)
      ⟨0,hs⟩ (.of_forall fun t => an t s) (prod.mono fun _ e => e s) (bd s) (lim s)
    exact ⟨f,Complex.analyticOnNhd_univ_iff_differentiable.mp af,fun z => (hf z).1⟩
  obtain ⟨P,deg,coef,h⟩ := interpolate_rows inf rows pick
  refine ⟨P,deg,coef,fun s z => ⟨h s z,?_⟩⟩
  have den := ((c s).tendsto (0,z)).comp
    (tendsto_inv_atTop_zero.prodMk_nhds (tendsto_const_nhds (x := z)))
  exact tendsto_nhds_unique (lim s z) ((den.mul (h s z)).congr'
    (prod.mono fun t e => (e s z).symm))

end Matheron.Boundary
