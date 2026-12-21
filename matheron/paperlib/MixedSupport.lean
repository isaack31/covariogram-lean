import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Countable
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A coefficient identity for two polygonal chord transforms.
The second list is shifted by one, so both largest exponents are h.
The auxiliary polynomials have already been translated to have top
exponent zero. -/
open Set Polynomial
noncomputable section
namespace Matheron.Boundary
namespace Mixed

abbrev Coeff := ℝ → ℝ[X]

/-- Equality of coefficients in U P = V Q after aligning the two
leading terms. Zero coefficients on either list are allowed. -/
def Relation (Γ : AddSubgroup ℝ) (U V : Coeff) : Prop :=
  ∃ (S : Finset ℝ) (P Q : Coeff), 0 ∈ S ∧ P 0 ≠ 0 ∧ Q 0 ≠ 0 ∧
    (∀ y ∈ S, y ∈ Γ ∧ y ≤ 0) ∧
    ∀ x, ∑ y ∈ S, U (x-y) * P y = ∑ y ∈ S, V (x-y) * Q y

variable {Γ : AddSubgroup ℝ} {U V : Coeff} {h : ℝ}

private theorem leading {S : Finset ℝ} {P Q : Coeff} {x : ℝ}
    (mem : 0 ∈ S) (eq : ∑ y ∈ S, U (x-y) * P y = ∑ y ∈ S, V (x-y) * Q y)
    (drop : ∀ y ∈ S, y ≠ 0 → U (x-y) = 0 ∧ V (x-y) = 0) :
    U x * P 0 = V x * Q 0 := by
  rw [Finset.sum_eq_single_of_mem 0 mem (fun y hy ne => mul_eq_zero_of_left (drop y hy ne).1 _),
    Finset.sum_eq_single_of_mem 0 mem (fun y hy ne => mul_eq_zero_of_left (drop y hy ne).2 _),
    sub_zero] at eq
  exact eq

/-- If a second congruence class occurs, its largest index must
reproduce the ratio of the two top polynomial coefficients. -/
theorem Relation.support (rel : Relation Γ U V)
    (fin : {x | U x ≠ 0 ∨ V x ≠ 0}.Finite)
    (upper : ∀ x, U x ≠ 0 ∨ V x ≠ 0 → x ≤ h)
    (exclude : ∀ x < h, U x ≠ 0 → V x ≠ 0 → U x * V h ≠ V x * U h) :
    ∀ x, U x ≠ 0 ∨ V x ≠ 0 → h-x ∈ Γ := by
  classical
  obtain ⟨S,P,Q,mem,np,nq,neg,eq⟩ := rel
  have top := leading mem (eq h) (by
    intro y hy ne
    have q := lt_of_le_of_ne (neg y hy).2 ne
    by_contra! contra
    exact (show h < h-y by linarith).not_ge (upper _ (by tauto)))
  intro z hz
  by_contra bad
  let T := fin.toFinset.filter fun x => h-x ∉ Γ
  have inside (x) : x ∈ T ↔ (U x ≠ 0 ∨ V x ≠ 0) ∧ h-x ∉ Γ := by simp [T]
  obtain ⟨x,hx,maximal⟩ := T.exists_max_image id ⟨z,(inside z).mpr ⟨hz,bad⟩⟩
  obtain ⟨used,out⟩ := (inside x).mp hx
  have low : x < h := lt_of_le_of_ne (upper x used) fun he => out (by rw [he,sub_self]; exact Γ.zero_mem)
  have both := leading mem (eq x) (by
    intro y hy ne
    have q := lt_of_le_of_ne (neg y hy).2 ne
    have hc : h-(x-y) ∉ Γ := fun hm => out (by
      rw [show h-x = h-(x-y)-y by ring]
      exact Γ.sub_mem hm (neg y hy).1)
    have no : x-y ∉ T := fun ht => (show x < x-y by linarith).not_ge (maximal _ ht)
    rw [inside] at no
    by_contra! c
    exact no ⟨by tauto,hc⟩)
  have uv : U x ≠ 0 ∧ V x ≠ 0 := by
    have iff : U x = 0 ↔ V x = 0 := by
      simpa [np,nq] using (show U x * P 0 = 0 ↔ V x * Q 0 = 0 by rw [both])
    tauto
  apply exclude x low uv.1 uv.2
  apply mul_right_cancel₀ nq
  calc
    _ = U x * (V h * Q 0) := by ring
    _ = U h * (U x * P 0) := by rw [← top]; ring
    _ = V x * U h * Q 0 := by rw [both]; ring

end Mixed
end Matheron.Boundary
