import GridPivot
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Polynomial.Basic

/-! Continuation of a finite-rank matrix of translates. Only the kernel
is holomorphic. No regularity of either matrix factor is required. -/

open Set Module
noncomputable section
namespace Matheron.DoubleTilt

variable {ι κ : Type} {a : ι → ℝ} {b : κ → ℝ} {H : ℂ → ℂ}

theorem extend_zeros (many : ¬ (range a).Countable)
    (an : Differentiable ℂ H) (zero : ∀ i, H (a i) = 0) (z : ℂ) : H z = 0 := by
  by_contra nz
  apply many
  refine ((Boundary.grid_countable an ⟨z,nz⟩).image Complex.re).mono ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨a i,zero i,Complex.ofReal_re _⟩

/-- After continuation to arbitrary translates, a dependence can be
chosen to annihilate one extra scalar per translate. -/
theorem dependent_translates {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (v : ι → V) (w : κ → V →ₗ[ℝ] ℂ)
    (left : ¬ (range a).Countable) (right : ¬ (range b).Countable)
    (an : Differentiable ℂ H) (eq : ∀ i j, H (a i + (b j : ℂ)) = w j (v i))
    (t : ℕ → ℂ) (f : ℕ → ℝ) :
    ∃ (n : ℕ) (c : Fin n → ℝ), (∃ i, c i ≠ 0) ∧ (∑ i, c i * f i) = 0 ∧
      ∀ z : ℂ, ∑ i, c i • H (z + t i) = 0 := by
  let L := Finsupp.linearCombination ℝ v
  let T (z : ℂ) := Finsupp.linearCombination ℝ (fun i => H (a i + z))
  have ker (z : ℂ) : L.rangeRestrict.ker ≤ (T z).ker := by
    intro u hu
    have zero : L u = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hu)
    apply LinearMap.mem_ker.mpr
    apply extend_zeros (H := fun y => T y u) right _ _ z
    · simp only [T,Finsupp.linearCombination_apply,Finsupp.sum]
      exact Differentiable.fun_sum fun i _ =>
        (an.comp ((differentiable_const _).add differentiable_id)).const_smul _
    · intro j
      have h := congrArg (w j) zero
      simpa only [T,L,Finsupp.linearCombination_apply,Finsupp.sum,eq,map_sum,map_smul,
        map_zero] using h
  have surj := LinearMap.range_eq_top.mp L.range_rangeRestrict
  let U := (↥L.range →ₗ[ℝ] ℂ) × ℝ
  let g (j : ℕ) : U := (LinearMap.liftOfSurjective surj ⟨T (t j),ker (t j)⟩,f j)
  let n := finrank ℝ U + 1
  have dep : ¬ LinearIndependent ℝ (fun j : Fin n => g j) := by
    intro h
    simpa [n] using h.fintype_card_le_finrank
  obtain ⟨c,hc,nz⟩ := Fintype.not_linearIndependent_iff.mp dep
  refine ⟨n,c,nz,?_,fun z => ?_⟩
  · simpa only [map_sum,map_smul,smul_eq_mul,map_zero,g,LinearMap.snd_apply]
      using congrArg (LinearMap.snd ℝ (↥L.range →ₗ[ℝ] ℂ) ℝ) hc
  apply extend_zeros (H := fun x => ∑ j : Fin n, c j • H (x + t j)) left _ _ z
  · exact Differentiable.fun_sum fun j _ =>
      (an.comp (differentiable_id.add (differentiable_const (t j)))).const_smul (c j)
  · intro i
    have he := congrArg (LinearMap.fst ℝ (↥L.range →ₗ[ℝ] ℂ) ℝ) hc
    simp only [map_sum,map_smul,map_zero,LinearMap.fst_apply,g] at he
    have h := DFunLike.congr_fun he (L.rangeRestrict (Finsupp.single i 1))
    simpa only [LinearMap.sum_apply,
      LinearMap.smul_apply,LinearMap.zero_apply,LinearMap.equivOfSurjective_apply,
      T,Finsupp.linearCombination_single,one_smul] using h

/-- Expand the two slope polynomials in the rectangular monomial basis. -/
theorem slope_rank {x : ι → ℝ} {y : κ → ℝ} {d e : ℕ}
    {P : ι → Polynomial ℝ} {Q : κ → Polynomial ℝ}
    (dp : ∀ i, (P i).natDegree ≤ d) (dq : ∀ j, (Q j).natDegree ≤ e) :
    ∃ (v : ι → Fin (d+1) × Fin (e+1) → ℝ)
      (w : κ → (Fin (d+1) × Fin (e+1) → ℝ) →ₗ[ℝ] ℂ),
      ∀ i j, ((P i).eval (y j) * (Q j).eval (x i) : ℝ) = w j (v i) := by
  let v (i : ι) (k : Fin (d+1) × Fin (e+1)) := (P i).coeff k.1 * (x i)^k.2.val
  let w (j : κ) := ∑ k : Fin (d+1) × Fin (e+1),
    ((y j)^k.1.val * (Q j).coeff k.2) •
      (LinearMap.proj k : (Fin (d+1) × Fin (e+1) → ℝ) →ₗ[ℝ] ℝ)
  refine ⟨v,fun j => Complex.ofRealCLM.toLinearMap.comp (w j),fun i j => ?_⟩
  apply congrArg Complex.ofReal
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (dp i)),
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (dq j)),
      ← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  simp only [w,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,Fintype.sum_prod_type,Finset.mul_sum,v]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Matheron.DoubleTilt
