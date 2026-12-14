import BoundaryWitness
import IrreducibleSix

open Set Module MeasureTheory
open scoped Pointwise ENNReal
noncomputable section
namespace Matheron.Boundary
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K P Q : Set E₆}
    {T : Set ↥(directions P ⊓ directions Q : Submodule ℝ E₆)} {c : ℝ}

/-- The linear excess needed in the comparison of two scales. If a
common lower bound is not strict anywhere, the uniform sections split
the difference body. Otherwise a single destination works for every x. -/
theorem split_or_linear_excess (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (d : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 2)
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    (hc : 0 < c) (lo : ∀ x ∈ P, c ≤ area P T x) :
    Splits (K-K) ∨ ∃ y ∈ P, ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ P, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      c + ε*t ≤ area P T ((1-t) • x+t • y) := by
  by_cases high : ∃ y ∈ P, c < area P T y
  · obtain ⟨y,hy,gt⟩ := high
    let b := Real.sqrt (area P T y) - Real.sqrt c
    have hb : 0 < b := sub_pos.mpr (Real.sqrt_lt_sqrt hc.le gt)
    refine Or.inr ⟨y,hy,2 * Real.sqrt c * b,by positivity,?_⟩
    intro x hx t ht ht'
    have hz := v hx hy (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)
    have root : Real.sqrt c + t*b ≤ Real.sqrt (area P T ((1-t) • x+t • y)) := by
      rw [show Real.sqrt c + t*b = (1-t) * Real.sqrt c + t * Real.sqrt (area P T y) by
        unfold b; ring]
      exact (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (lo x hx))
        (sub_nonneg.mpr ht')) le_rfl).trans
        ((root_concave k v d kt vt nt).2 hx hy (sub_nonneg.mpr ht') ht (sub_add_cancel _ _))
    refine le_trans ?_ ((pow_le_pow_left₀ (by positivity) root 2).trans_eq
      (Real.sq_sqrt (hc.le.trans (lo _ hz))))
    nlinarith only [Real.sq_sqrt hc.le,sq_nonneg (t*b)]
  · left
    have same (x) (hx : x ∈ P) : volume (sectionAt P (directions P ⊓ directions Q) x + T) =
        ENNReal.ofReal c := by
      have e := le_antisymm (le_of_not_gt (fun h => high ⟨x,hx,h⟩)) (lo x hx)
      rw [← e,area,measureReal_def,ENNReal.ofReal_toReal
        ((section_compact k _ x).add kt).measure_lt_top.ne]
    obtain ⟨z,hz⟩ := hK.full.mono interior_subset
    rw [sum] at hz
    obtain ⟨a,ha,_,_,_⟩ := hz
    have unif : UniformVolume P (directions Q) :=
      ⟨a,ha,T,kt,vt,nt,by rw [same _ ha]; exact (ENNReal.ofReal_pos.mpr hc).ne',
        fun x hx => (same _ hx).trans (same _ ha).symm⟩
    exact (splits_of_translates hK sum k v dq (unif.translates k v)).difference

end Matheron.Boundary
