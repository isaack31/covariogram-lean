import CapCenter

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

namespace Caps

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
theorem select_disjoint {ι : Type} (s : Finset ι) (D : ι → Set E) :
    ∃ r : Finset ι, r ⊆ s ∧ (r : Set ι).PairwiseDisjoint D ∧
      ∀ i ∈ s, i ∈ r ∨ ∃ j ∈ r, (D i ∩ D j).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨r,rs,dis,cov⟩ := ih
    by_cases h : ∃ j ∈ r, (D i ∩ D j).Nonempty
    · refine ⟨r,rs.trans (Finset.subset_insert _ _),dis,fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl|hs
      · exact Or.inr h
      · exact cov _ hs
    · refine ⟨insert i r,Finset.insert_subset_insert i rs,?_,fun k hk => ?_⟩
      · rw [Finset.coe_insert]
        refine Set.pairwiseDisjoint_insert.mpr ⟨dis,?_⟩
        intro j hj _
        exact Set.disjoint_iff_forall_ne.mpr fun x hx y hy e => h ⟨j,hj,x,hx,e.symm ▸ hy⟩
      · rcases Finset.mem_insert.mp hk with rfl|hs
        · exact Or.inl (Finset.mem_insert_self _ _)
        rcases cov _ hs with h|⟨j,hj,kj⟩
        · exact Or.inl (Finset.mem_insert_of_mem h)
        · exact Or.inr ⟨j,Finset.mem_insert_of_mem hj,kj⟩

def core (S : Set E) := shrink (centre S) 2⁻¹ S

theorem core_subset (hK : Body K) : core K ⊆ K := by
  rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  exact hK.convex (centre_mem hK) hy (by norm_num) (by norm_num) (by norm_num)

theorem core_depth (hK : Body K) (hL : Body L) (sub : L ⊆ K) {x y : E}
    (hx : x ∈ L) (hy : y ∈ core L) (v : E) :
    depth hK v x ≤ (4 * 2 ^ Module.finrank ℝ E) * depth hK v y := by
  obtain ⟨_,⟨z,hz,rfl⟩,rfl⟩ := hy
  have b := centre_le hK hL sub hx v
  have d := depth_nonneg hK v (sub hz)
  change depth hK v x ≤ _ * depth hK v ((1-(2:ℝ)⁻¹) • centre L + (2:ℝ)⁻¹ • z)
  rw [depth_affine _ _ _ _ _ _ (by norm_num)]
  linarith only [b,mul_nonneg (show (0:ℝ) ≤ 2 ^ Module.finrank ℝ E by positivity) d]

theorem selection (hK : Body K) {t : ℝ} (ht : 0 < t) (s : Finset E) :
    ∃ r : Finset E, r ⊆ s ∧ (r : Set E).PairwiseDisjoint (fun u => core (cap hK u t)) ∧
      ∀ u ∈ s, ∃ v ∈ r, cap hK u t ⊆ cap hK v (4 * 2 ^ Module.finrank ℝ E * t) := by
  obtain ⟨r,rs,dis,cov⟩ := select_disjoint s (fun u => core (cap hK u t))
  refine ⟨r,rs,dis,fun u hu => ?_⟩
  have c : ∃ v ∈ r, (core (cap hK u t) ∩ core (cap hK v t)).Nonempty := by
    rcases cov u hu with h|h
    · have l := (cap_body hK u ht).full.mono interior_subset
      obtain ⟨x,hx⟩ := l
      have m : (1-(2:ℝ)⁻¹) • centre (cap hK u t) + (2:ℝ)⁻¹ • x ∈ core (cap hK u t) :=
        ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨u,h,_,m,m⟩
    · exact h
  obtain ⟨v,hv,y,hy,hy'⟩ := c
  refine ⟨v,hv,fun x hx => ⟨hx.1,?_⟩⟩
  have b := core_depth hK (cap_body hK u ht) inter_subset_left hx hy v
  exact b.trans (mul_le_mul_of_nonneg_left (core_subset (cap_body hK v ht) hy').2 (by positivity))

end Caps

end Matheron
