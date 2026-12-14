import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Basic.Real.Basic

open Module
namespace Matheron.Slice

variable {E Y : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup Y] [Module ℝ Y]

/-- In a five-dimensional slice, U is the unchanged factor, V the
reflected one. S is the direction space of B and T that of the slice C.
The two rank lower bounds come from the asymmetric projections of B and C.
The conclusion places the symmetric part of B in the original overlap. -/
theorem vertical_factor (S T U V : Submodule ℝ E) (π : E →ₗ[ℝ] Y)
    (pair : finrank ℝ U ≤ 2 ∨ finrank ℝ V ≤ 2)
    (dis : Disjoint U V)
    (stable : S ⊓ T ≤ ((S ⊓ T) ⊓ U) ⊔ ((S ⊓ T) ⊓ V))
    (kill : S ⊓ T ≤ LinearMap.ker π)
    (rankS : finrank ℝ S = 4) (rankW : finrank ℝ (S ⊓ T : Submodule ℝ E) = 2)
    (base : 2 ≤ finrank ℝ (LinearMap.range (π.comp (S ⊓ U : Submodule ℝ E).subtype)))
    (slice : 2 ≤ finrank ℝ (T ⊓ V : Submodule ℝ E)) :
    S ⊓ V ≤ S ⊓ T := by
  rcases pair with left|right
  · have rank := LinearMap.finrank_range_add_finrank_ker
      (π.comp (S ⊓ U : Submodule ℝ E).subtype)
    have small : finrank ℝ (S ⊓ U : Submodule ℝ E) ≤ 2 :=
      (Submodule.finrank_mono inf_le_right).trans left
    have ker : LinearMap.ker (π.comp (S ⊓ U : Submodule ℝ E).subtype) = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    have incl : S ⊓ T ≤ S ⊓ V := by
      intro x hx
      obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (stable hx)
      have zero : u = 0 := by
        let z : (S ⊓ U : Submodule ℝ E) := ⟨u,hu.1.1,hu.2⟩
        have h : z ∈ LinearMap.ker (π.comp (S ⊓ U : Submodule ℝ E).subtype) := kill hu.1
        rw [ker,Submodule.mem_bot] at h
        exact congrArg Subtype.val h
      rw [zero,zero_add]
      exact ⟨hv.1.1,hv.2⟩
    have zero : (S ⊓ U) ⊓ (S ⊓ V) = (⊥ : Submodule ℝ E) :=
      disjoint_iff.mp (dis.mono inf_le_right inf_le_right)
    have sum := Submodule.finrank_sup_add_finrank_inf_eq (S ⊓ U) (S ⊓ V)
    rw [zero,finrank_bot] at sum
    have cap : finrank ℝ ((S ⊓ U) ⊔ (S ⊓ V) : Submodule ℝ E) ≤ finrank ℝ S :=
      Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
    exact (Submodule.eq_of_le_of_finrank_le incl (by omega)).ge
  · have eq := Submodule.eq_of_le_of_finrank_le
      (show T ⊓ V ≤ V from inf_le_right) (right.trans slice)
    exact inf_le_inf_left S (show V ≤ T from eq.symm.le.trans inf_le_left)

end Matheron.Slice
