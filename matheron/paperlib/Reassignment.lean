import IrreducibleSix

open Set Module
open scoped Pointwise
noncomputable section
namespace Matheron
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q R C : Set E₆}

/-- A split with one small summand and the other of rank at most four
reduces to the disjoint case or to the shared-line theorem. -/
theorem direct_of_ranks (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (sum : K = P+Q) (diff : L = P-Q)
    (k : IsCompact P) (v : Convex ℝ P) (k' : IsCompact Q) (v' : Convex ℝ Q)
    (rp : finrank ℝ (directions P) ≤ 4) (rq : finrank ℝ (directions Q) ≤ 4)
    (small : finrank ℝ (directions P) ≤ 3 ∨ finrank ℝ (directions Q) ≤ 3) :
    Direct K L := by
  have rank := Submodule.finrank_sup_add_finrank_inf_eq (directions P) (directions Q)
  rw [directions_sup_of_sum hK sum,finrank_top,finrank_euclideanSpace_fin] at rank
  by_cases z : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 0
  · exact Direct.of_disjoint hK sum diff (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp z))
  have line : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 1 := by omega
  have h := AmbiguousSplit.of_line hK bad sum diff k v k' v' line (by omega) (by omega)
  have ih (m : ℕ) (lo : 3 ≤ m) (hi : m ≤ 4) : AllDirect (m+1) := by
    interval_cases m
    · exact allDirect_four
    · exact allDirect_five
  exact h.shared_line hK hL eq line (ih _ (by omega) rp) (ih _ (by omega) rq)

private theorem add_rank (inc : C ⊆ directions Q) (rank : finrank ℝ (directions Q) ≤ 4) :
    finrank ℝ (directions (C+Q)) ≤ 4 := by
  refine (Submodule.finrank_mono ?_).trans rank
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨a,ha,x,hx,rfl⟩,_,⟨b,hb,y,hy,rfl⟩,rfl⟩
  change a+x-(b+y) ∈ directions Q
  rw [show a+x-(b+y) = (a-b)+(x-y) by abel]
  exact (directions Q).add_mem ((directions Q).sub_mem (inc ha) (inc hb))
    (Submodule.subset_span ⟨x,hx,y,hy,rfl⟩)

/-- A symmetric body in the common plane may be reassigned to the other
summand before counting dimensions. Translations are absorbed into R. -/
def Removable (P Q : Set E₆) : Prop :=
  ∃ R C : Set E₆, IsCompact R ∧ Convex ℝ R ∧ IsCompact C ∧ Convex ℝ C ∧
    -C = C ∧ C ⊆ directions Q ∧ P = R+C ∧ finrank ℝ (directions R) ≤ 3

theorem Removable.direct (a : Removable P Q) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (sum : K = P+Q) (diff : L = P-Q) (k : IsCompact Q) (v : Convex ℝ Q)
    (rank : finrank ℝ (directions Q) ≤ 4) : Direct K L := by
  obtain ⟨R,C,c,w,u,g,sym,inc,rfl,rp⟩ := a
  rw [add_assoc] at sum
  have other : L = R-(C+Q) := by
    rw [diff,sub_eq_add_neg,sub_eq_add_neg,neg_add,sym,add_assoc]
  exact direct_of_ranks hK hL eq bad sum other c w (u.add k) (g.add v) (by omega)
    (add_rank inc rank) (.inl rp)

theorem IrreducibleOverlap.no_removal (h : IrreducibleOverlap K L P Q)
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) : ¬ Removable P Q ∧ ¬ Removable Q P := by
  have a := h.plane.1
  constructor
  · exact fun f => h.left ((f.direct hK hL eq bad a.sum a.diff a.right.1 a.right.2.1
      h.plane.2.2.1.le).splits bad)
  · intro f
    obtain ⟨R,C,c,w,u,g,sym,inc,rp,r⟩ := f
    have sum : K = C+P+R := by rw [a.sum,rp]; ac_rfl
    have diff : L = C+P-R := by
      rw [a.diff,rp,sub_eq_add_neg,sub_eq_add_neg,neg_add,sym]
      ac_rfl
    have d := direct_of_ranks hK hL eq bad sum diff (u.add a.left.1) (g.add a.left.2.1)
      c w (add_rank inc h.plane.2.1.le) (by omega) (.inr r)
    exact h.left (d.splits bad)

end Matheron
