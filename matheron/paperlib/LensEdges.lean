import LensDeficit
import LensReal

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D S : Set Base}

variable {n : RealTest}

/-- Maximizers on a possibly nonconvex closed support. -/
def contacts (D : Set Base) (n : RealTest) :=
  {x ∈ D | ∀ y ∈ D, n y ≤ n x}

theorem contacts_sub (D S : Set Base) (n : RealTest) :
    contacts (D-S) n = contacts D n - contacts S (-n) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x,hx,y,hy,rfl⟩,h⟩
    refine ⟨x,⟨hx,fun a ha => ?_⟩,y,⟨hy,fun z hz => ?_⟩,rfl⟩
    · have e := h _ (sub_mem_sub ha hy)
      simpa only [map_sub,sub_le_sub_iff_right] using e
    · have e := h _ (sub_mem_sub hx hz)
      simpa only [map_sub,neg_apply,neg_le_neg_iff,sub_le_sub_iff_left] using e
  · rintro _ ⟨x,⟨hx,f⟩,y,⟨hy,g⟩,rfl⟩
    refine ⟨sub_mem_sub hx hy,?_⟩
    rintro _ ⟨a,ha,z,hz,rfl⟩
    rw [map_sub,map_sub]
    exact sub_le_sub (f a ha) (by simpa using g z hz)

theorem convex_contacts (b : Convex ℝ D) (n : RealTest) : Convex ℝ (contacts D n) := by
  intro x hx y hy a d ha hd eq
  refine ⟨b hx.1 hy.1 ha hd eq,fun z hz => ?_⟩
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  calc
    n z = a*n z + d*n z := by rw [← add_mul,eq,one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hx.2 z hz) ha)
      (mul_le_mul_of_nonneg_left (hy.2 z hz) hd)

private theorem two_intervals (τ : RealTest) (b : Convex ℝ D) {u v w : ℝ}
    (gap : u+w < v) (sub : ∀ x ∈ D, τ x ∈ Icc u (u+w) ∨ τ x ∈ Icc v (v+w))
    {x y : Base} (hx : x ∈ D) (hy : y ∈ D) : τ y - τ x ≤ w := by
  obtain ⟨t,ht,gt⟩ := exists_between gap
  have no (lo : τ x ≤ u+w) (hi : v ≤ τ y) : False := by
    obtain ⟨p,hp,e⟩ := b.isPreconnected.intermediate_value hx hy τ.continuous.continuousOn
      (show t ∈ Icc (τ x) (τ y) from ⟨lo.trans ht.le,gt.le.trans hi⟩)
    rcases sub p hp with h|h
    · exact ht.not_ge (e ▸ h.2)
    · exact gt.not_ge (e ▸ h.1)
  rcases sub x hx with ⟨l,h⟩|⟨l,h⟩ <;> rcases sub y hy with ⟨a,d⟩|⟨a,d⟩
  · linarith
  · exact (no h a).elim
  · linarith
  · linarith

/-- If the compact set S has at most two separated contacts above and
the opposite base face fits in a strip of width w, then the upper
base face has projected length at most w. Points (w=0) are allowed. -/
theorem edge_bound (sym : S-D = D-S) (sc : IsCompact S) (ne : S.Nonempty)
    (b : Convex ℝ D) (n τ : RealTest) (u v l w : ℝ) (gap : u+w < v)
    (ends : ∀ x ∈ contacts S n, τ x = u ∨ τ x = v)
    (strip : ∀ y ∈ contacts D (-n), τ y ∈ Icc l (l+w))
    {x y : Base} (hx : x ∈ contacts D n) (hy : y ∈ contacts D n) :
    τ y - τ x ≤ w := by
  obtain ⟨q,hq,g⟩ := sc.exists_isMaxOn ne (-n).continuous.continuousOn
  have below : q ∈ contacts S (-n) := ⟨hq,fun _ ha => g ha⟩
  refine two_intervals τ (convex_contacts b n) (u := u+τ q-(l+w)) (v := v+τ q-(l+w))
    (by linarith) ?_ hx hy
  intro p hp
  have m := sub_mem_sub hp below
  rw [← contacts_sub,← sym,contacts_sub] at m
  obtain ⟨a,ha,d,hd,e⟩ := m
  have eq := congrArg τ (show a-d = p-q from e)
  rw [map_sub,map_sub] at eq
  obtain ⟨j,t⟩ := strip d hd
  rcases ends a ha with i|i
  · left;constructor <;> linarith
  · right;constructor <;> linarith

end Matheron.Fibre.Modes.Horizontal
