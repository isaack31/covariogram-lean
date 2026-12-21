import GridDivisors

/-! Strictly positive log-concave coefficient sequences in one
finite-dimensional space cannot approach a nonzero polynomial. -/
open Filter Module
open scoped Topology
noncomputable section
namespace Matheron.DoubleTilt

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Divide a hypothetical linear relation by its first active entry.
Ratios at every later index vanish, contradicting finite dimension. -/
theorem ratio_obstruction (p : ℕ → E →ₗ[ℝ] ℝ) (x : ℕ → E)
    (pos : ∀ n j, 0 < p j (x n))
    (decr : ∀ n, Antitone fun j => p (j+1) (x n) / p j (x n)) (D : ℕ) :
    ¬ Tendsto (fun n => p (D+1) (x n) / p D (x n)) atTop (𝓝 0) := by
  intro small
  have far (i j : ℕ) (lo : D ≤ i) (hi : i < j) :
      Tendsto (fun n => p j (x n) / p i (x n)) atTop (𝓝 0) := by
    induction j,hi using Nat.le_induction with
    | base =>
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small
        (fun n => (div_pos (pos n _) (pos n _)).le) (fun n => decr n lo)
    | succ j hj ih =>
      have step : Tendsto (fun n => p (j+1) (x n) / p j (x n)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small
          (fun n => (div_pos (pos n _) (pos n _)).le) (fun n => decr n (by omega))
      have prod := step.mul ih
      rw [zero_mul] at prod
      exact prod.congr (fun n => div_mul_div_cancel₀ (pos n j).ne')
  apply Module.Finite.not_linearIndependent_of_infinite (R := ℝ) (fun j : ℕ => p (D+j))
  rw [linearIndependent_iff']
  intro s c eq j hj
  by_contra nz
  let t := s.filter (fun k => c k ≠ 0)
  have non : t.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,nz⟩⟩
  let m := t.min' non
  have hm : m ∈ s ∧ c m ≠ 0 := Finset.mem_filter.mp (t.min'_mem non)
  let a (k n : ℕ) := c k * (p (D+k) (x n) / p (D+m) (x n))
  have term (k) (hk : k ∈ s) :
      Tendsto (a k) atTop (𝓝 (if k = m then c m else 0)) := by
    by_cases h : k = m
    · subst k
      simp [a,div_self (pos _ _).ne']
    simp only [h,↓reduceIte]
    by_cases z : c k = 0
    · simp [a,z]
    have l : m ≤ k := t.min'_le k (Finset.mem_filter.mpr ⟨hk,z⟩)
    simpa [a] using (far (D+m) (D+k) (by omega) (by omega)).const_mul (c k)
  have limit := tendsto_finsetSum s term
  have zero (n : ℕ) : ∑ k ∈ s, a k n = 0 := by
    have e := congrArg (fun g : E →ₗ[ℝ] ℝ => g (x n)) eq
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply] at e
    simp only [a,← mul_div_assoc,← Finset.sum_div,e,zero_div]
  have result := tendsto_nhds_unique limit
    ((tendsto_const_nhds (x := (0:ℝ))).congr (fun n => (zero n).symm))
  exact hm.2 (by simpa [hm.1] using result)

theorem no_polynomial_limit (p : ℕ → E →ₗ[ℝ] ℝ) (x : ℕ → E)
    (pos : ∀ n j, 0 < p j (x n))
    (decr : ∀ n, Antitone fun j => p (j+1) (x n) / p j (x n))
    {c : ℕ → ℝ} (lim : ∀ j, Tendsto (fun n => p j (x n)) atTop (𝓝 (c j)))
    {D : ℕ} (nz : c D ≠ 0) : c (D+1) ≠ 0 := by
  intro gone
  apply ratio_obstruction p x pos decr D
  simpa only [gone,zero_div,Pi.div_def] using (lim (D+1)).div (lim D) nz

end Matheron.DoubleTilt
