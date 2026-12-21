import ImproperWave

/-! A choice-free specification of the improper integral. Both ends
can move independently and may tend to finite boundary points. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact

/-- Convergence along all closed intervals in the effective domain
ordered by inclusion. This definition also covers finite domains. -/
def ImproperProfile (J : Set ℝ) (φ : ℝ → ℝ) (k : ℝ) (A : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, ∀ ε > (0:ℝ), ∃ x ∈ J, ∃ y ∈ J, x ≤ y ∧
    ∀ l ∈ J, ∀ r ∈ J, l ≤ x → y ≤ r → dist (profileWave (Icc l r) φ k t) (A t) < ε

theorem ImproperProfile.unique {J : Set ℝ} {φ : ℝ → ℝ} {k : ℝ} {A B : ℝ → ℂ}
    (h : ImproperProfile J φ k A) (g : ImproperProfile J φ k B) : A = B := by
  funext t
  by_contra ne
  have pos := dist_pos.mpr ne
  obtain ⟨x,hx,y,hy,_,f⟩ := h t (dist (A t) (B t)/2) (by positivity)
  obtain ⟨u,hu,v,hv,_,e⟩ := g t (dist (A t) (B t)/2) (by positivity)
  have l : min x u ∈ J := by rcases min_choice x u with h|h <;> rwa [h]
  have r : max y v ∈ J := by rcases max_choice y v with h|h <;> rwa [h]
  have af := f _ l _ r (min_le_left _ _) (le_max_left _ _)
  have bf := e _ l _ r (min_le_right _ _) (le_max_right _ _)
  rw [dist_comm] at af
  exact (dist_triangle (A t) (profileWave (Icc (min x u) (max y v)) φ k t) (B t)).not_gt
    (by linarith only [af,bf])

theorem SupportedPhase.improper (p : SupportedPhase) {k : ℝ} (pk : 0 < k) :
    ImproperProfile p.domain p.φ k (p.H k) := by
  intro t ε hε
  obtain ⟨n,h⟩ := (SupportedPhase.eventually_large (|t| + 16/ε)).exists
  refine ⟨_,p.mem _,_,p.mem _,p.ends n,?_⟩
  intro l hl r hr left right
  apply lt_of_le_of_lt (dist_triangle _ (profileWave (p.cut n) p.φ k t) _)
  rw [dist_comm _ (p.H k t),dist_eq_norm,dist_eq_norm]
  exact (add_le_add (p.outer_error hl hr left right (by positivity) pk h)
    (p.error (by positivity) pk h)).trans_lt (by rw [div_div_eq_mul_div]; linarith)

end Matheron.Contact
