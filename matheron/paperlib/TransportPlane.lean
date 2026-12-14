import ProductCoordinates
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Transport

abbrev V := ℝ × ℝ
abbrev Form := V →L[ℝ] ℝ

def area (v w : V) : ℝ := v.1 * w.2 - v.2 * w.1

theorem collinear {v w : V} (hv : v ≠ 0) (h : area v w = 0) :
    ∃ t : ℝ, w = t • v := by
  unfold area at h
  by_cases a : v.1 = 0
  · have b : v.2 ≠ 0 := fun e => hv (Prod.ext a e)
    refine ⟨w.2 / v.2, Prod.ext ?_ ?_⟩
    · simp [a] at h ⊢
      exact (h.resolve_left b)
    · simp [b]
  refine ⟨w.1 / v.1, Prod.ext ?_ ?_⟩
  · simp [a]
  · simp only [Prod.smul_snd, smul_eq_mul]
    field_simp
    linarith

theorem area_map (M : V →L[ℝ] V) (v w : V) :
    area (M v) (M w) = M.det * area v w := by
  have coord (a : V) : M a = a.1 • M (1,0) + a.2 • M (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  change _ = LinearMap.det M.toLinearMap * _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two, coord v, coord w]
  simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr, area]
  ring

private theorem tangent_line {g : Form} (hg : g ≠ 0) {v w : V}
    (hv : g v = 0) (hw : g w = 0) : area v w = 0 := by
  by_contra h
  apply hg
  apply ContinuousLinearMap.ext
  intro a
  have id : area v w • a = area a w • v + area v a • w := by
    ext <;> simp [area] <;> ring
  have e := congrArg g id
  simp only [map_smul, map_add, hv, hw, smul_eq_mul, mul_zero, add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left h

/-- An area-preserving differential reversing a nonzero covector
acts by minus the identity on its kernel. -/
theorem reverse_tangent {g : Form} {M : V →L[ℝ] V} (hg : g ≠ 0)
    (det : M.det = 1) (rev : ∀ w, g (M w) = -g w) (v : V) (hv : g v = 0) :
    M v = -v := by
  have ex : ∃ w, g w ≠ 0 := by
    by_contra! h
    exact hg (ContinuousLinearMap.ext h)
  obtain ⟨w, hw⟩ := ex
  have a := tangent_line hg (v := M w + w) (w := M v) (by simp [rev]) (by simp [rev,hv])
  have b := area_map M w v
  rw [det, one_mul] at b
  have c : area w (M v + v) = 0 := by
    simp only [area, Prod.fst_add, Prod.snd_add] at a b ⊢
    linarith
  obtain ⟨t, ht⟩ := collinear (show w ≠ 0 from fun e => hw (by simp [e])) c
  have e := congrArg g ht
  simp only [map_smul, map_add, rev, smul_eq_mul, neg_add_cancel] at e
  rw [(mul_eq_zero.mp e.symm).resolve_right hw, zero_smul] at ht
  exact eq_neg_of_add_eq_zero_left ht

end Matheron.Transport
