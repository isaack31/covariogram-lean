import SideTail
import TailTransport

/-! The ordinary phase case. Only the singular real zeros of the
area transform must lie in the indicated subgroup of the grid. -/
open Set Filter Matheron.Liu
open scoped Real Pointwise Topology
noncomputable section
namespace Matheron.DoubleTilt.Turn

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {S : Set E} {u v : E} {s : ℕ → ℂ} {Γ : Type*} [AddCommGroup Γ] {X Y : Γ}

def SingularGrid (S : Set E) (u v : E) (X Y : Γ) : Prop :=
  ∀ w z : ℝ, exponentialTransform S (coord u v 0 w z) = 0 →
    fderiv ℂ (exponentialTransform S) (coord u v 0 w z) = 0 →
    ∃ i j : ℤ, w = i*π ∧ z = j*π ∧ i • X + j • Y = 0

private theorem locked {i j : ℤ} {R : ℝ} (small : R < π)
    (close : |(i:ℝ)*π-j*π| ≤ R) : i = j := by
  rw [← sub_mul,abs_mul,abs_of_pos Real.pi_pos] at close
  have lt : |(i:ℝ)-j| < 1 :=
    (mul_lt_mul_iff_left₀ Real.pi_pos).mp ((close.trans_lt small).trans_eq (one_mul _).symm)
  have int : |i-j| < 1 := by exact_mod_cast lt
  have b := abs_lt.mp int
  omega

theorem SingularGrid.at_level (h : SingularGrid S u v X Y) {R : ℝ} (small : R < π)
    (n p k : ℕ) (off : p • X + (n+k) • Y ≠ 0) : Regular S u v n (p*π) (k*π) R := by
  intro w z hw hz hit bad
  have eq : coord u v n w z = coord u v 0 w (n*π+z : ℝ) := by
    simp [coord]
  rw [eq] at hit bad
  obtain ⟨i,j,a,b,phase⟩ := h _ _ hit bad
  have ai : i = (p:ℤ) := locked small (by push_cast; rwa [← a])
  have bj : j = ((n+k:ℕ):ℤ) := locked small (by
    push_cast
    rw [← b,add_mul,add_sub_add_left_eq_sub]
    exact hz)
  apply off
  rwa [ai,bj,natCast_zsmul,natCast_zsmul] at phase

theorem SingularGrid.regular_columns (h : SingularGrid S u v X Y)
    (nx : X ≠ 0) (good : X + X ≠ 0 ∨ Y ≠ X) : RegularColumns S u v := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (show (0:ℝ) < π/4 by positivity))] with r hr
  change r < π/4 at hr
  have small : 4*r < π := by linarith
  refine Eventually.of_forall fun n => ?_
  obtain ⟨p,hp,le,a,b⟩ := free_column nx good n
  refine ⟨p,⟨hp,le⟩,?_,?_⟩
  · simpa using h.at_level small n p 0 a
  simpa using h.at_level small n p 1 b

/-- The selected edge gives a half-ray for every factorization,
except possibly in the order-two phase case. -/
theorem SingularGrid.single_tail (h : SingularGrid S u v X Y)
    (nx : X ≠ 0) (good : X + X ≠ 0 ∨ Y ≠ X)
    (body : Body S) (sym : -S = S) (one : supportValue S 0 v = 1)
    (lim : SideLimit S u v s) : SingleTail S :=
  Turn.single_tail body sym one lim (h.regular_columns nx good)

end Matheron.DoubleTilt.Turn
