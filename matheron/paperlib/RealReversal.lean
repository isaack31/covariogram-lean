import ContactDrop

/-! Reverse a complex polynomial at its ambient degree and retain
the real parts of its coefficients. Nothing is assumed about its
effective degree or about the individual complex jets. -/
open Set Filter Polynomial
open scoped Topology
noncomputable section
namespace Matheron.Liu

def realReverse (b : ℕ → ℂ) (d : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (d+1), C (b k).re * X^(d-k)

theorem realReverse_degree (b : ℕ → ℂ) (d : ℕ) : (realReverse b d).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.sub_le _ _))

theorem realReverse_eval (b : ℕ → ℂ) (d : ℕ) (r : ℝ) :
    (realReverse b d).eval r = (revSum b d r).re := by
  simp only [realReverse,revSum,eval_finsetSum,eval_C_mul,eval_pow,eval_X,
    Complex.re_sum,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]

local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {K : Set E} {i j : V} {f g Z : V → ℂ} {p q : E} {n l : ℕ} {P : ℂ → ℂ[X]}

def realJet (f : V → ℂ) (i : V) (n : ℕ) (v : V) : ℝ[X] :=
  realReverse (fun k => (k.factorial : ℂ)⁻¹ * lineJet f k i v) n

theorem Along.real_eval (af : Along f i n) (v : V) {t : ℝ} (ht : t ≠ 0) :
    (realJet f i n v).eval t⁻¹ * t^n = (f (v + (t:ℂ) • i)).re := by
  rw [← af.recover v ht,realJet,realReverse_eval,← Complex.ofReal_pow,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rfl

theorem TiltRow.eval_real (row : TiltRow K g f q p j i l n 0 Z P)
    (hK : Body K) (sb : ShiftBound g) (rj : ∃ y, j = axis y) (ri : ∃ x, i = axis x)
    {s : ℝ} (ps : 0 < s) :
    0 ≤ (realReverse (P 0).coeff l).eval s⁻¹ ∧
    (P 0).eval (s:ℂ) = ↑((realReverse (P 0).coeff l).eval s⁻¹ * s^l) := by
  obtain ⟨a,pa,eq⟩ := row.nonnegative hK sb rj ri s
  have id := revSum_recover (P 0).coeff l ps.ne'
  rw [← eval_eq_sum_range' (Nat.lt_succ_of_le (row.degree 0)),eq,← Complex.ofReal_pow] at id
  have re := congrArg Complex.re id
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at re
  rw [realReverse_eval,re,eq]
  exact ⟨nonneg_of_mul_nonneg_left (pa.trans re.ge) (pow_pos ps _),rfl⟩

theorem TiltRow.real_top (row : TiltRow K g f q p j i l n 0 Z P)
    (hK : Body K) (sb : ShiftBound g) (rj : ∃ y, j = axis y) (ri : ∃ x, i = axis x)
    (nz : (P 0).coeff l ≠ 0) : 0 < (realReverse (P 0).coeff l).eval 0 := by
  let A := revSum (P 0).coeff l
  have c : Continuous A := by unfold A revSum; fun_prop
  have lim : Tendsto (fun s : ℝ => A s⁻¹) atTop (𝓝 ((P 0).coeff l)) := by
    simpa only [Function.comp_def,A,revSum_zero] using
      (c.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have ok : ∀ᶠ s in atTop, 0 ≤ (A s⁻¹).re ∧ (A s⁻¹).im = 0 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s ps
    obtain ⟨b,hb,e⟩ := row.nonnegative hK sb rj ri s
    have id := revSum_recover (P 0).coeff l ps.ne'
    rw [← eval_eq_sum_range' (Nat.lt_succ_of_le (row.degree 0)),e] at id
    have eq : A s⁻¹ = (↑(b / s^l):ℂ) := by
      rw [Complex.ofReal_div,Complex.ofReal_pow,eq_div_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ps.ne'))]
      exact id
    rw [eq,Complex.ofReal_im,Complex.ofReal_re]
    exact ⟨by positivity,rfl⟩
  have re := ge_of_tendsto ((Complex.continuous_re.tendsto _).comp lim) (ok.mono fun _ h => h.1)
  have im : ((P 0).coeff l).im = 0 :=
    tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp lim)
      (tendsto_const_nhds.congr' (ok.mono fun _ h => h.2.symm))
  rw [realReverse_eval,revSum_zero]
  exact re.lt_of_ne (fun eq => nz (Complex.ext eq.symm im))

end Matheron.Liu
