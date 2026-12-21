import SupportTrig
import SupportHinge

/-! The central interval controls the horizontal width. Off this
interval the same integrand pays for the loss in the face term. -/
open Set MeasureTheory Filter Real
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Profile
local notation "P" => ℝ × ℝ
variable {C U : Set P} {r δ M N : ℝ}

private theorem Width.int_spread (k : Width C 1) (r N : ℝ) :
    IntegrableOn (fun t => spread r (absc C t)) (Icc (-N) N) := by
  have f : Continuous (spread r) := by unfold spread; fun_prop
  refine (integrable_const (μ := volume.restrict (Icc (-N) N)) (2 : ℝ)).mono'
    (f.measurable.comp k.mono.measurable).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  change ‖spread r (absc C t)‖ ≤ 2
  rw [Real.norm_eq_abs,abs_of_nonneg (spread_nonneg _ _)]
  exact (min_le_left _ _).trans (by linarith only [neg_one_le_cos (r*(1-absc C t))])

theorem Width.spread_mass (k : Width C 1) (r : ℝ)
    (escape : ¬ ∀ᵐ t : ℝ, cos (r*(1-absc C t)) = 1 ∨ cos (r*(1+absc C t)) = 1)
    (a : ℝ) : ∃ M ≥ a, 0 < ∫ t in Icc (-M) M, spread r (absc C t) := by
  by_contra! h
  apply escape
  let R (n : ℕ) := max a (n : ℝ)
  have nn : 0 ≤ fun t => spread r (absc C t) := fun _ => spread_nonneg _ _
  have ae (n : ℕ) : ∀ᵐ t : ℝ, t ∈ Icc (-R n) (R n) → spread r (absc C t) = 0 := by
    have eq := le_antisymm (h (R n) (le_max_left _ _)) (integral_nonneg nn)
    exact (ae_restrict_iff' measurableSet_Icc).mp
      ((integral_eq_zero_iff_of_nonneg nn (k.int_spread r (R n))).mp eq)
  filter_upwards [ae_all_iff.mpr ae] with t ht
  obtain ⟨n,hn⟩ := exists_nat_ge |t|
  have hz := ht n (abs_le.mp (hn.trans (le_max_right a _)))
  unfold spread at hz
  rcases le_total (1-cos (r*(1-absc C t))) (1-cos (r*(1+absc C t))) with p|p
  · rw [min_eq_left p] at hz
    exact Or.inl (sub_eq_zero.mp hz).symm
  rw [min_eq_right p] at hz
  exact Or.inr (sub_eq_zero.mp hz).symm

private def correction (C U : Set P) (r δ N : ℝ) :=
  ∫ t in Icc (-N) N, increment r δ (absc C t) (absc U t)

private theorem Width.int_increment (k : Width C 1) (u : Width U δ) (r N : ℝ) :
    IntegrableOn (fun t => increment r δ (absc C t) (absc U t)) (Icc (-N) N) := by
  have a := (k.add u).int_cos_diff r N
  have b := k.int_cos_diff r N
  simp only [k.absc_add u] at a
  simp only [mul_one] at b
  exact (a.const_mul (sin r)).sub (b.const_mul (sin (r*(1+δ))))

private theorem Width.oscillation_diff (k : Width C 1) (u : Width U δ) (r N : ℝ) :
    sin r * oscillation (C+U) (1+δ) r N - sin (r*(1+δ)) * oscillation C 1 r N =
      r*(sin r*sin (r*(1+δ))) * face U δ N + correction C U r δ N := by
  have a := (k.add u).int_cos_diff r N
  have b := k.int_cos_diff r N
  simp only [k.absc_add u] at a
  simp only [mul_one] at b
  have faces : face (C+U) (1+δ) N = face C 1 N + face U δ N := by
    unfold face
    rw [k.sup_add u,k.sup_add u]
    ring
  unfold oscillation correction increment
  simp only [k.absc_add u,mul_one,faces]
  rw [integral_sub (a.const_mul _) (b.const_mul _),integral_const_mul,integral_const_mul]
  ring

private theorem control_deficit (u : Width U δ) (pr : 0 < r)
    (small : r*δ ≤ (1-|cos r|)/4) (pm : 0 ≤ M)
    (left : ∀ t < -M, sin r ^ 2 ≤ 1 - cos (r*(1-absc C t)))
    (right : ∀ t > M, sin r ^ 2 ≤ 1 - cos (r*(1+absc C t))) (t : ℝ) :
    r/8 * sin r ^ 2 * deficit δ t (absc U t) ≤
      increment r δ (absc C t) (absc U t) +
        r/8 * sin r ^ 2 * (Icc (-M) M).indicator (fun _ => 2*δ) t := by
  obtain ⟨p,q,s⟩ := increment_bounds pr small (absc C t) (u.bound t)
  obtain ⟨lo,hi⟩ := abs_le.mp (u.bound t)
  by_cases h : t ∈ Icc (-M) M
  · rw [indicator_of_mem h]
    have pi := (mul_nonneg (div_nonneg (mul_nonneg pr.le u.nn) (by norm_num : (0:ℝ) ≤ 4))
      (spread_nonneg _ _)).trans p
    apply le_add_of_nonneg_of_le pi
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold deficit
    split <;> linarith only [lo,hi]
  rw [indicator_of_notMem h,mul_zero,add_zero]
  rcases lt_or_ge t (-M) with a|a
  · rw [deficit,ite_eq_right (a.trans_le (neg_nonpos.mpr pm)).not_ge,mul_right_comm]
    exact (mul_le_mul_of_nonneg_left (left _ a)
      (mul_nonneg (by positivity) (by linarith only [lo]))).trans q
  have b : M < t := lt_of_not_ge (fun e => h ⟨a,e⟩)
  rw [deficit,ite_eq_left (pm.trans b.le),mul_right_comm]
  exact (mul_le_mul_of_nonneg_left (right _ b)
    (mul_nonneg (by positivity) (sub_nonneg.mpr hi))).trans s

private theorem Width.control_window (k : Width C 1) (u : Width U δ) (pr : 0 < r)
    (small : r*δ ≤ (1-|cos r|)/4) (pm : 0 ≤ M) (mn : M ≤ N)
    (left : ∀ t < -M, sin r ^ 2 ≤ 1 - cos (r*(1-absc C t)))
    (right : ∀ t > M, sin r ^ 2 ≤ 1 - cos (r*(1+absc C t))) :
    (r/4 * ∫ t in Icc (-M) M, spread r (absc C t)) * δ ≤ correction C U r δ N ∧
    r/8 * sin r ^ 2 * (2 * supAt U 0 - face U δ N) ≤ correction C U r δ N +
      r/8 * sin r ^ 2 * (volume.real (Icc (-M) M) * (2*δ)) := by
  have i := k.int_increment u r N
  have sub : Icc (-M) M ⊆ Icc (-N) N := Icc_subset_Icc (neg_le_neg mn) mn
  constructor
  · have j := k.int_spread r N
    have p := integral_mono (j.const_mul (r*δ/4)) i
      (fun t => (increment_bounds pr small (absc C t) (u.bound t)).1)
    rw [integral_const_mul] at p
    have a := setIntegral_mono_set j (.of_forall fun _ => spread_nonneg _ _)
      (.of_forall fun _ h => sub h)
    have b : 0 ≤ r*δ/4 := div_nonneg (mul_nonneg pr.le u.nn) (by norm_num)
    unfold correction
    convert (mul_le_mul_of_nonneg_left a b).trans p using 1
    ring
  let c := r/8 * sin r ^ 2
  have j := (integrable_const (μ := volume.restrict (Icc (-N) N)) (2*δ)).indicator
    (measurableSet_Icc (a := -M) (b := M))
  have h := integral_mono ((u.int_deficit N).const_mul c) (i.add (j.const_mul c))
    (control_deficit u pr small pm left right)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,u.integral_deficit (pm.trans mn),integral_add i (j.const_mul c),
    integral_const_mul,setIntegral_indicator measurableSet_Icc,
    inter_eq_self_of_subset_right sub,setIntegral_const,smul_eq_mul] at h
  exact h

/-- Only the sum of the two opposite face terms has a prescribed sign. -/
theorem Width.window_pair (k : Width C 1) (u : Width U δ) (pr : 0 < r)
    (small : r*δ ≤ (1-|cos r|)/4) (hs : sin r ^ 2 / 8 ≤ sin r * sin (r*(1+δ)))
    (pm : 0 ≤ M) (mn : M ≤ N)
    (left : ∀ t < -M, sin r ^ 2 ≤ 1 - cos (r*(1-absc C t)))
    (right : ∀ t > M, sin r ^ 2 ≤ 1 - cos (r*(1+absc C t))) :
    let a := r/4 * ∫ t in Icc (-M) M, spread r (absc C t)
    let b := r/8 * sin r ^ 2
    let H := sin r * (oscillation (C+U) (1+δ) r N + oscillation (C+(-U)) (1+δ) r N) -
      sin (r*(1+δ)) * (oscillation C 1 r N + oscillation C 1 r N)
    a*δ ≤ H ∧ 2*b*height U ≤ H + 4*b*volume.real (Icc (-M) M)*δ := by
  obtain ⟨p,q⟩ := k.control_window u pr small pm mn left right
  obtain ⟨s,t⟩ := k.control_window u.neg pr small pm mn left right
  have ni := integral_nonneg (μ := volume.restrict (Icc (-M) M))
    (show 0 ≤ fun t => spread r (absc C t) from fun _ => spread_nonneg _ _)
  have nn := mul_nonneg (mul_nonneg (show 0 ≤ r/4 by positivity) ni) u.nn
  have low : r/8 * sin r ^ 2 ≤ r * (sin r * sin (r*(1+δ))) := by
    linarith only [mul_le_mul_of_nonneg_left hs pr.le]
  have m := mul_le_mul_of_nonneg_right low (u.face_nonneg N)
  have v := mul_nonneg (show 0 ≤ r/8 * sin r ^ 2 by positivity) (u.face_nonneg N)
  have x := k.oscillation_diff u r N
  have y := k.oscillation_diff u.neg r N
  dsimp only [height]
  exact ⟨by linarith only [p,s,nn,m,v,x,y],by linarith only [q,t,m,x,y]⟩

end Matheron.Profile
