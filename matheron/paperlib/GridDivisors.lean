import GridRecursion
import FiniteRays

/-! A positive two-sided exponential rate supplies infinitely many
distinct zeros to the countability theorem. -/
open Set Filter Polynomial Matheron.Liu
open scoped Topology ComplexConjugate
noncomputable section
namespace Matheron.Boundary
variable {Z f : ℂ → ℂ} {r : ℝ} {n : ℕ}

private theorem subexponential (P : ℂ[X]) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ‖P.eval (t:ℂ)‖ < Real.exp (ε*t) := by
  let S := Finset.range (P.natDegree+1)
  let A := ∑ k ∈ S, ‖P.coeff k‖
  have sm := (isLittleO_pow_exp_pos_mul_atTop P.natDegree pe).const_mul_left A
  filter_upwards [sm.bound (by norm_num : (0:ℝ) < 1/2),eventually_ge_atTop (1:ℝ)]
    with t ht pt
  have p := zero_lt_one.trans_le pt
  have limit : A*t^P.natDegree < Real.exp (ε*t) := by
    refine lt_of_le_of_lt (le_abs_self _) ?_
    simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at ht
    exact ht.trans_lt (by linarith [Real.exp_pos (ε*t)])
  refine lt_of_le_of_lt ?_ limit
  rw [eval_eq_sum_range' (Nat.lt_succ_self _)]
  unfold A S
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg p.le]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ pt (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) (norm_nonneg _)

/-- The growth can be tested on a subsequence of the real line. -/
def OppositeGrowth (f : ℂ → ℂ) : Prop :=
  ∃ ε > (0:ℝ), ∃ᶠ t : ℝ in atTop, Real.exp (ε*t) ≤ ‖f t * f (-(t:ℂ))‖

theorem OppositeGrowth.not_exp_polynomial (g : OppositeGrowth f) (c : ℂ) (P : ℂ[X])
    (eq : ∀ t, f t = Complex.exp (c*t) * P.eval t) : False := by
  obtain ⟨ε,pe,high⟩ := g
  obtain ⟨t,up,lo⟩ := (high.and_eventually (subexponential (P * P.comp (-X)) pe)).exists
  rw [eq,eq,mul_mul_mul_comm,← Complex.exp_add,mul_neg,add_neg_cancel,Complex.exp_zero,
    one_mul] at up
  rw [eval_mul,eval_comp,eval_neg,eval_X] at lo
  exact lo.not_ge up

theorem OppositeGrowth.infinite (g : OppositeGrowth f) (ray : Ray f)
    (real : ∀ z, f (conj z) = conj (f z)) : {z | f z = 0}.Infinite := by
  intro fin
  obtain ⟨c,P,_,eq⟩ := ray.exp_polynomial fin real
  exact g.not_exp_polynomial c P eq

/-- A normalized divisor of the transform of a copy of scale 1/r.
Only inclusion of zero sets, without multiplicities, is necessary. -/
structure GridDivisor (Z f : ℂ → ℂ) (r : ℝ) : Prop where
  ray : Ray f
  real : ∀ z, f (conj z) = conj (f z)
  growth : OppositeGrowth f
  zeros : ∀ z, f z = 0 → Z (z/r) = 0

def factorScales (Z : ℂ → ℂ) (F : Fin n → ℂ → ℂ) : Set ℝ :=
  {r | 0 < r ∧ ∃ a : Fin n → ℂ, GridDivisor Z (fun z => ∑ i, a i * F i z) r}

theorem countable_factorScales (an : Differentiable ℂ Z) (nz : Z 0 ≠ 0)
    (F : Fin n → ℂ → ℂ) (hf : ∀ i, Differentiable ℂ (F i)) :
    (factorScales Z F).Countable := by
  let G (i : Fin n) (z _ : ℂ) := F i z
  have hol (i) : GridEntire (G i) := by
    refine ⟨fun _ => hf i,fun _ => differentiable_const _,fun c => ?_⟩
    exact (hf i).comp ((differentiable_const c).mul differentiable_id)
  refine ((countable_gridScales (grid_countable an ⟨0,nz⟩) G hol).image Complex.re).mono ?_
  rintro r ⟨pr,a,d⟩
  have nr := Complex.ofReal_ne_zero.mpr pr.ne'
  refine ⟨r,⟨a,⟨0,d.ray.at_zero.trans_ne one_ne_zero⟩,?_⟩,Complex.ofReal_re _⟩
  intro fin
  apply d.growth.infinite d.ray d.real
  refine (fin.image (fun z => z*(r:ℂ))).subset ?_
  intro z hz
  refine ⟨z/r,⟨d.zeros z hz,?_⟩,div_mul_cancel₀ _ nr⟩
  rw [div_mul_cancel₀ _ nr]
  exact hz

end Matheron.Boundary
