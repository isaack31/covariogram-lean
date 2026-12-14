import MomentProducts
import MomentParity
import SquareTensor

open Set Filter MeasureTheory Matheron.Moments
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes

/-- Vertical coordinates have been chosen so the tested functional is
the sum of the two coordinates. -/
def heightPower (n : ℕ) (w : Base) : ℂ :=
  ((w.1 : ℂ) + w.2)^n / (n.factorial : ℂ)

/-- A local condition on the moments of each planar fibre. There is no
transform or comparison of covariograms in this hypothesis. -/
def SectionMoments (P Q : Profile) (k : Kernel) (K : Set Chart) : Prop :=
  ∀ n : ℕ, ∀ p : Base × Base, (∫ w in fibre K p, heightPower n w) =
    (P.D ×ˢ Q.D).indicator (fun z =>
      Moments.mix k (fun i => P.power i z.1) (fun j => Q.power j z.2) (n+2)) p

variable {P Q : Profile} {k : Kernel} {K : Set Chart}

private def weight (f g : Test) (p : Base × Base) := Complex.exp (f p.1) * Complex.exp (g p.2)

private theorem separate_height (h : IsCompact K) (f g : Test) (n : ℕ) :
    (∫ p in K, weight f g p.1 * heightPower n p.2) =
    ∫ p : Base × Base, weight f g p * ∫ w in fibre K p, heightPower n w := by
  let F (p : Chart) := weight f g p.1 * heightPower n p.2
  have int : Integrable (K.indicator F) ((volume : Measure (Base × Base)).prod volume) :=
    (integrable_indicator_iff h.measurableSet).mpr
      ((show Continuous F by unfold F weight heightPower; fun_prop).continuousOn.integrableOn_compact h)
  rw [Measure.volume_eq_prod,← integral_indicator h.measurableSet,integral_prod _ int]
  apply integral_congr_ae
  filter_upwards with p
  have m : MeasurableSet (fibre K p) :=
    h.isClosed.measurableSet.preimage (measurable_const.prodMk measurable_id)
  rw [← integral_indicator m,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : (p,w) ∈ K <;> simp [F,hw,fibre]

private theorem mixed_integral (P Q : Profile) (k : Kernel) (f g : Test) (n : ℕ) :
    (∫ z in P.D ×ˢ Q.D, weight f g z *
      Moments.mix k (fun i => P.power i z.1) (fun j => Q.power j z.2) n) =
    Moments.mix k (P.raw f) (Q.raw g) n := by
  let x (i : ℕ) (u : Base) := Complex.exp (f u) * P.power i u
  let y (j : ℕ) (v : Base) := Complex.exp (g v) * Q.power j v
  let F (ij : ℕ × ℕ) (z : Base × Base) := k ij.1 ij.2 * (x ij.1 z.1 * y ij.2 z.2)
  have int (ij : ℕ × ℕ) : Integrable (F ij) ((volume.restrict P.D).prod (volume.restrict Q.D)) :=
    ((tilted_integrable P.k (P.powerInt ij.1) f).mul_prod
      (tilted_integrable Q.k (Q.powerInt ij.2) g)).const_mul _
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  trans ∫ z, ∑ ij ∈ Finset.antidiagonal n, F ij z
    ∂((volume.restrict P.D).prod (volume.restrict Q.D))
  · apply integral_congr_ae
    filter_upwards with z
    rw [Moments.mix,Finset.mul_sum]
    exact Finset.sum_congr rfl fun ij _ => by unfold weight F x y; ring
  rw [integral_finsetSum _ (fun i _ => int i)]
  refine Finset.sum_congr rfl fun ij _ => ?_
  unfold F
  rw [integral_const_mul,integral_prod_mul,← mul_assoc]
  rfl

theorem SectionMoments.integral (l : SectionMoments P Q k K) (h : IsCompact K)
    (f g : Test) (n : ℕ) :
    (∫ p in K, weight f g p.1 * heightPower n p.2) =
    Moments.mix k (P.raw f) (Q.raw g) (n+2) := by
  rw [separate_height h,← mixed_integral,← integral_indicator (P.k.prod Q.k).measurableSet]
  apply integral_congr_ae
  filter_upwards with z
  rw [l n z]
  by_cases hz : z ∈ P.D ×ˢ Q.D <;> simp [hz]

set_option maxHeartbeats 650000 in
private theorem joint_sum (h : IsCompact K) (f g : Test) (t : ℂ) :
    HasSum (fun n => (∫ p in K, weight f g p.1 * heightPower n p.2) * t^n)
      (laplace K (diagonal f g t)) := by
  let F (n : ℕ) (p : Chart) := weight f g p.1 * heightPower n p.2 * t^n
  let T (p : Chart) := t * ((p.2.1 : ℂ) + p.2.2)
  obtain ⟨R,j⟩ := h.exists_bound_of_continuousOn (show Continuous T by unfold T;fun_prop).continuousOn
  have ig : IntegrableOn (fun p : Chart => ‖weight f g p.1‖) K :=
    (show Continuous (fun p : Chart => weight f g p.1)
    by unfold weight; fun_prop).norm.continuousOn.integrableOn_compact h
  have e := NormedSpace.expSeries_div_hasSum_exp R
  let b (n : ℕ) (p : Chart) := ‖weight f g p.1‖ * (R^n / (n.factorial : ℝ))
  have u (n : ℕ) (p : Chart) :
      F n p = weight f g p.1 * (T p ^ n / (n.factorial : ℂ)) := by
    simp only [F,T,heightPower,mul_pow]
    ring
  simp only [laplace,← integral_mul_const]
  refine hasSum_integral_of_dominated_convergence (F := F) b
    (fun n => (show Continuous (F n) by unfold F weight heightPower;fun_prop).aestronglyMeasurable)
    ?_ (Eventually.of_forall fun x => e.summable.mul_left _) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem h.measurableSet] with p hp
    rw [u,norm_mul,norm_div,norm_pow,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (j p hp) n) (by positivity)) (norm_nonneg _)
  · simp only [b,tsum_mul_left,e.tsum_eq]
    exact ig.mul_const _
  · filter_upwards with p
    have d : Complex.exp (diagonal f g t p) = weight f g p.1 * Complex.exp (T p) := by
      simp [weight,diagonal,T,mul_add,Complex.exp_add,mul_assoc]
    simp only [u,d]
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (T p)).mul_left _

theorem SectionMoments.expands (l : SectionMoments P Q k K) (h : IsCompact K)
    (e : EvenKernel k) (f g : Test) :
    Expands (Moments.mix k (P.raw f) (Q.raw g)) (fun t => t^2 * laplace K (diagonal f g t)) := by
  intro t
  apply (hasSum_nat_add_iff' 2).mp
  have z : Starts (Moments.mix k (P.raw f) (Q.raw g)) 2 := by
    intro n hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;>
      simp [Moments.mix,Finset.Nat.sum_antidiagonal_succ,e.1,
        show k 1 0 = 0 from e.2 1 0 rfl,show k 0 1 = 0 from e.2 0 1 rfl]
  rw [Finset.sum_eq_zero (fun i hi => mul_eq_zero_of_left (z i (Finset.mem_range.mp hi)) _),
    sub_zero]
  refine ((joint_sum h f g t).mul_left (t^2)).congr_fun fun n => ?_
  rw [l.integral h,pow_add]
  ring

end Matheron.Fibre.Modes
