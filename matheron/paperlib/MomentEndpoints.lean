import MomentParity

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Matheron.Fibre.Modes.Profile

variable (P : Profile)

def endpoint (t : ℂ) := horizontal P.D (fun x => Complex.exp (t * P.r x))

set_option maxHeartbeats 650000 in
theorem endpoint_series (t : ℂ) (f : Test) :
    HasSum (fun n => t^n / (n.factorial : ℂ) * P.moment n f) (P.endpoint t f) := by
  let F (n : ℕ) (x : Base) := t^n / (n.factorial : ℂ) * (Complex.exp (f x) * P.power n x)
  obtain ⟨S,hS,b⟩ := P.bounded
  obtain ⟨R,j⟩ := hS.exists_bound_of_continuousOn
    (show Continuous (fun x : Base => t * (x.2 : ℂ)) by fun_prop).continuousOn
  have ig : IntegrableOn (fun x => ‖Complex.exp (f x)‖) P.D := by
    simpa [power,IntegrableOn] using (tilted_integrable P.k (P.powerInt 0) f).norm
  have e := NormedSpace.expSeries_div_hasSum_exp R
  let g (n : ℕ) (x : Base) := R^n / (n.factorial : ℝ) * ‖Complex.exp (f x)‖
  have u (n : ℕ) (x : Base) :
      F n x = (t * (P.r x : ℂ))^n / (n.factorial : ℂ) * Complex.exp (f x) := by
    simp only [F,power,mul_pow]
    ring
  simp only [moment,horizontal,← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence (F := F) g
    (fun n => ((tilted_integrable P.k (P.powerInt n) f).const_mul _).aestronglyMeasurable)
    ?_ (Eventually.of_forall fun x => e.summable.mul_right _) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem P.k.measurableSet] with x hx
    rw [u,norm_mul,norm_div,norm_pow,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (j _ (b x hx)) n) (by positivity)) (norm_nonneg _)
  · simp only [g,tsum_mul_right,e.tsum_eq]
    exact ig.const_mul _
  · filter_upwards with x
    simp only [u]
    rw [mul_comm (Complex.exp (f x))]
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (t * P.r x)).mul_right _

variable {P}

private theorem EvenMoments.swap (h : P.EvenMoments) (v : Varies P.D P.r)
    (m n : ℕ) (f : Test) :
    P.moment m f * P.moment n (-f) = P.moment m (-f) * P.moment n f := by
  refine congrFun (((P.entire_moment m).mul (P.reflected_entire n)).eq_of_eventuallyEq
    ((P.reflected_entire m).mul (P.entire_moment n)) (z₀ := 0) ?_) f
  filter_upwards [((P.entire_moment 0) 0 trivial).continuousAt.eventually_ne (P.mass_ne v)]
    with t ht
  apply mul_right_cancel₀ ht
  have a := h m t
  have b := h n t
  unfold defect at a b
  linear_combination P.moment n t * a - P.moment m t * b

theorem EvenMoments.exchange (h : P.EvenMoments) (v : Varies P.D P.r) (t u : ℂ)
    (f : Test) :
    P.endpoint t f * P.endpoint u (-f) = P.endpoint t (-f) * P.endpoint u f := by
  have inner (n : ℕ) : P.moment n f * P.endpoint u (-f) =
      P.moment n (-f) * P.endpoint u f := by
    apply HasSum.unique ((P.endpoint_series u (-f)).mul_left _)
    refine HasSum.congr_fun ((P.endpoint_series u f).mul_left _) fun m => ?_
    linear_combination (u^m / (m.factorial : ℂ)) * h.swap v n m f
  apply HasSum.unique ((P.endpoint_series t f).mul_right _)
  refine HasSum.congr_fun ((P.endpoint_series t (-f)).mul_right _) fun n => ?_
  linear_combination (t^n / (n.factorial : ℂ)) * inner n

end Matheron.Fibre.Modes.Profile
