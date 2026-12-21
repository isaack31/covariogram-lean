import ContactDrop

/-! No contact or limiting measure on the opposite side is needed.
The normalized leading jet of the other factor stays bounded under
every real shift, including one tending to negative infinity. -/
open Set Filter Polynomial
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Liu
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {K : Set E} {i j : V} {f g Z : V → ℂ} {p q : E} {n l : ℕ} {P : ℂ → ℂ[X]}

theorem TiltRow.negative_bound (row : TiltRow K f g p q i j n l 0 Z P)
    (prodK : ∀ v, exponentialTransform K v = f v * g v)
    (ri : ∃ x, i = axis x) (rj : ∃ y, j = axis y) (sg : ShiftBound g)
    (af : Along (recentered f p) i n) (nf : lineJet (recentered f p) n i 0 ≠ 0)
    (ag : Along (recentered g q) j l) (zero : (P 0).coeff n = 0)
    (pred : (P 0).coeff (n-1) = 0) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in atTop,
      ‖(t:ℂ)^2 * (Z ((↑(-t):ℂ) • i) / exponentialTransform K ((↑(-t):ℂ) • i))‖ ≤ C := by
  let A := revSum (P 0).coeff (n-1-1)
  let B (x : ℝ) := reversedJet (recentered f p) i n x 0
  have ca : Continuous A := by unfold A revSum; fun_prop
  have cb : Continuous B := by unfold B reversedJet revSum; fun_prop
  have nz : B 0 ≠ 0 := by
    unfold B
    rw [reversedJet_zero]
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) nf
  have neg : Tendsto (fun t : ℝ => (-t)⁻¹) atTop (𝓝 0) := by
    simpa only [Pi.neg_def,inv_neg,neg_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have lim := (((ca.tendsto 0).div (cb.tendsto 0) nz).comp neg).norm
  obtain ⟨M,bd⟩ := ag.jet_bound rj (sg.recenter q)
  have reduce (s : ℝ) (hs : s ≠ 0) :
      let v := (s:ℂ) • i
      (s:ℂ)^2 * (Z v / exponentialTransform K v) =
        A s⁻¹ / B s⁻¹ * (reversedJet (recentered g q) j l 0 v / recentered g q v) := by
    intro v
    have num : Z v * Complex.exp (-(v (p+q))) =
        reversedJet (recentered g q) j l 0 v * (P 0).eval (s:ℂ) := by
      have zz : (0:ℂ) • (0:V) = 0 := by ext1 x; exact zero_mul _
      simpa only [zz,add_zero,v] using row.product (s:ℂ) 0
    have den : exponentialTransform K v * Complex.exp (-(v (p+q))) =
        recentered f p v * recentered g q v := by
      rw [prodK,recentered,recentered,map_add,neg_add,Complex.exp_add]
      ring
    have ep : revSum (P 0).coeff n s⁻¹ * (s:ℂ)^n = (P 0).eval (s:ℂ) := by
      rw [revSum_recover _ _ hs,eval_eq_sum_range' (Nat.lt_succ_of_le (row.degree 0))]
    have ef : B s⁻¹ * (s:ℂ)^n = recentered f p v := by
      simpa only [zero_add,B,v] using af.recover 0 hs
    have drop : (s:ℂ)^2 * revSum (P 0).coeff n s⁻¹ = A s⁻¹ := by
      rw [sq,mul_assoc,revSum_pred zero hs,revSum_pred pred hs]
    rw [← mul_div_mul_right (Z v) (exponentialTransform K v) (Complex.exp_ne_zero (-(v (p+q)))),
      num,den,← ep,← ef,← drop,mul_comm (reversedJet _ _ _ _ _),mul_div_mul_comm,
      mul_div_mul_right _ _ (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hs))]
    ring
  refine ⟨(‖A 0 / B 0‖ + 1) * Real.exp M,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),lim.eventually
    (gt_mem_nhds (lt_add_one ‖A 0 / B 0‖))] with t pt ht
  have eq := reduce (-t) (neg_ne_zero.mpr pt.ne')
  dsimp only at eq
  rw [Complex.ofReal_neg,neg_sq,← Complex.ofReal_neg] at eq
  rw [eq,norm_mul]
  refine mul_le_mul ht.le ?_ (norm_nonneg _) (by positivity)
  obtain ⟨x,rfl⟩ := ri
  rw [axis_scale,norm_div]
  by_cases z : recentered g q (axis ((-t) • x)) = 0
  · rw [z,norm_zero,div_zero]
    exact (Real.exp_pos _).le
  exact (div_le_iff₀ (norm_pos_iff.mpr z)).mpr (bd _)

end Matheron.Liu
