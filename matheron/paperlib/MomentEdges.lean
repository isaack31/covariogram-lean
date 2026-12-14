import MomentPolynomial

open Set Metric MeasureTheory Filter
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Lift

variable {n : ℕ} {C D : Set Base} {r s : ℝ}

private theorem cont (n : ℕ) : Continuous (fun x => height x ^ n) :=
  height.continuous_of_finiteDimensional.pow _

theorem pure (c : Shape C) (h : Even n) : 0 < realMoment n C := by
  obtain ⟨ε,hε,u⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp c.origin)
  let p : Base := (ε/2,0)
  have hp : p ∈ ball (0 : Base) ε := by
    rw [mem_ball,dist_zero_right,Prod.norm_def]
    simp [p,Real.norm_eq_abs,abs_of_pos hε,hε]

  have ne : height p ^ n ≠ 0 := pow_ne_zero n (by
    change ε/2 + 0 ≠ 0
    linarith)
  have v := ((isOpen_ne_fun (cont n) continuous_const).inter isOpen_ball).measure_pos
    (volume : Measure Base) ⟨p,ne,hp⟩
  apply (integral_pos_iff_support_of_nonneg (μ := volume.restrict C)
    (fun x => h.pow_nonneg (height x)) ((cont n).continuousOn.integrableOn_compact c.compact)).mpr
  rw [Measure.restrict_apply' c.compact.measurableSet]
  exact lt_of_lt_of_le v (measure_mono (inter_subset_inter_right _ u))

theorem odd_zero (c : Shape C) (d : Shape D) (h : Odd n) (r s : ℝ) :
    realMoment n (r • C + s • D) = 0 := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let S := r • C + s • D
  have sym : -S = S := by
    simp [S,← smul_set_neg,c.sym,d.sym,add_comm]
  have k := (c.compact.smul r).add (d.compact.smul s)
  let f := S.indicator (fun x => height x ^ n)
  have e : (fun x => f (-x)) = fun x => -f x := by
    funext x
    have q : -x ∈ S ↔ x ∈ S := by change x ∈ -S ↔ _;rw [sym]
    by_cases hx : x ∈ S <;> simp [f,q,hx,h.neg_pow]
  have l := integral_neg_eq_self f volume
  rw [e,integral_neg] at l
  unfold realMoment
  rw [← integral_indicator k.measurableSet]
  change ∫ x, f x = 0
  linarith

private theorem scale (hr : 0 < r) :
    realMoment n (r • C) = r^(n+2) * realMoment n C := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have g := Measure.setIntegral_comp_smul volume (fun x => height x ^ n) C hr.ne'
  have e : Module.finrank ℝ Base = 2 := by simp [Base,Module.finrank_prod]
  simp only [map_smul,smul_eq_mul,mul_pow,integral_const_mul,e,
    abs_of_pos (inv_pos.mpr (pow_pos hr 2))] at g
  unfold realMoment
  rw [pow_add]
  field_simp at g
  linear_combination -g

private theorem small (c : Shape C) (d : Shape D) : ∃ ε : ℝ, 0 < ε ∧ ε • D ⊆ C := by
  obtain ⟨a,ha,u⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp c.origin)
  obtain ⟨R,hR,v⟩ := d.compact.isBounded.subset_ball_lt 0 0
  refine ⟨a/R,div_pos ha hR,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  apply u
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos ha hR)]
  have l := v hx
  rw [mem_ball,dist_zero_right] at l
  exact (mul_lt_mul_of_pos_left l (div_pos ha hR)).trans_eq (div_mul_cancel₀ _ hR.ne')

private theorem low {k : ℕ → ℕ → ℝ} (m : ℕ) (u : ℝ) :
    eval k (m+1) u 1 = k 0 (m+1) + u * eval (fun i j => k (i+1) j) m u 1 := by
  simp only [eval,Finset.Nat.sum_antidiagonal_succ,one_pow,mul_one,pow_zero,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Only the edge entries are used. A small copy of the second shape
in the first gives a strict lower bound on the right difference quotient. -/
theorem first_edge (c : Shape C) (d : Shape D) (h : Even n) {k : ℕ → ℕ → ℝ}
    (f : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → realMoment n (r • C + s • D) = eval k (n+2) r s) :
    0 < k 0 (n+2) ∧ 0 < k 1 (n+1) := by
  have w : realMoment n D = k 0 (n+2) := by
    have i := f 0 1 le_rfl zero_le_one
    rw [zero_smul_set (show C.Nonempty from ⟨_,interior_subset c.origin⟩),zero_add,one_smul,
      low,zero_mul,add_zero] at i
    exact i
  refine ⟨w ▸ pure d h,?_⟩
  obtain ⟨ε,hε,m⟩ := small c d
  let q := fun t => eval (fun i j => k (i+1) j) (n+1) t 1
  have u : Continuous q := by unfold q eval; fun_prop
  have bound : ε * realMoment n D ≤ q 0 := by
    refine ge_of_tendsto (u.continuousWithinAt (s := Ioi 0) (x := 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have tpos : 0 < t := ht
    have l : (t*ε+1) • D ⊆ t • C + (1:ℝ) • D := by
      rw [d.convex.add_smul (by positivity) zero_le_one,mul_smul]
      exact add_subset_add (smul_set_mono m) Subset.rfl
    have p : realMoment n ((t*ε+1) • D) ≤ realMoment n (t • C + (1:ℝ) • D) :=
      setIntegral_mono_set ((cont n).continuousOn.integrableOn_compact
        ((c.compact.smul t).add (d.compact.smul 1)))
        (Eventually.of_forall fun x => h.pow_nonneg (height x)) (Eventually.of_forall l)
    rw [scale (by positivity),f t 1 tpos.le zero_le_one,low] at p
    have b := pow_le_pow_right₀ (show 1 ≤ t*ε+1 by nlinarith) (show 1 ≤ n+2 by omega)
    rw [pow_one] at b
    have o := (mul_le_mul_of_nonneg_right b (pure d h).le).trans p
    change _ ≤ k 0 (n+2) + t * q t at o
    apply le_of_mul_le_mul_left _ tpos
    rw [← w] at o
    linarith
  have p := lt_of_lt_of_le (mul_pos hε (pure d h)) bound
  unfold q at p
  rwa [low,zero_mul,add_zero] at p

end Matheron.Fibre.Modes.Lift
