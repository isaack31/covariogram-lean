import LogEnvelope
import GrowthReduction

open Filter Set Metric MeasureTheory
open scoped Topology RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "W" => E →L[ℝ] ℂ
variable {f g : (E →L[ℝ] ℂ) → ℂ}

theorem grid_large (n i : ℕ) : 1 ≤ (Scales.grid n).t i := by
  apply Real.one_le_exp_iff.mpr
  positivity

theorem FiniteType.envelope (hf : FiniteType f) {S : Set W} (hc : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ S, ∀ t : ℝ, 1 ≤ t →
      max ‖f ((t : ℂ) • v)‖ (Real.exp (-(t^2))) ≤ Real.exp (t*C) := by
  obtain ⟨A,R,ha,hr,b⟩ := hf
  obtain ⟨D,d⟩ := hc.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  refine ⟨A + R*|D|,by positivity,?_⟩
  intro v hv t ht
  have p := zero_lt_one.trans_le ht
  apply max_le
  · apply (b _).trans
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg p.le]
    refine (mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp A)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp,mul_add]
    apply add_le_add (le_mul_of_one_le_left ha ht)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((d v hv).trans (le_abs_self D)) hr) p.le
  · exact Real.exp_le_exp.mpr ((neg_nonpos.mpr (sq_nonneg _)).trans (by positivity))

theorem FiniteType.logMean_bound (hf : FiniteType f) {S : Set W} (hc : IsCompact S) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ v ∈ S, logMean (Scales.grid n) f v ≤ C := by
  obtain ⟨C,_,b⟩ := hf.envelope hc
  refine ⟨C,fun n v hv => ?_⟩
  unfold logMean
  rw [← (Scales.grid n).const C]
  refine (Scales.grid n).mono fun i _ => ?_
  rw [cutLog,inv_mul_le_iff₀ ((Scales.grid n).pos i)]
  exact (Real.log_le_iff_le_exp (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _))).mpr
    (b v hv _ (grid_large n i))

private theorem product_cut {x y t C D p V : ℝ}
    (ht : 0 < t) (hv : 0 ≤ V)
    (bx : max x (Real.exp (-(t^2))) ≤ Real.exp (t*C))
    (by' : max y (Real.exp (-(t^2))) ≤ Real.exp (t*D))
    (bp : x*y ≤ Real.exp (V + t*p)) (h : max C D - p ≤ t) :
    t⁻¹ * Real.log (max x (Real.exp (-(t^2)))) +
    t⁻¹ * Real.log (max y (Real.exp (-(t^2)))) ≤ V/t + p := by
  have small (a : ℝ) (ha : a ≤ max C D) :
      Real.exp (-(t^2)) * Real.exp (t*a) ≤ Real.exp (V + t*p) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    have b : a - p ≤ t := (sub_le_sub_right ha _).trans h
    nlinarith [mul_le_mul_of_nonneg_left b ht.le]
  have px := (Real.exp_pos (-(t^2))).trans_le (le_max_right x _)
  have py := (Real.exp_pos (-(t^2))).trans_le (le_max_right y _)
  rw [← mul_add,← Real.log_mul px.ne' py.ne',inv_mul_le_iff₀ ht,
    mul_add,mul_div_cancel₀ V ht.ne',Real.log_le_iff_le_exp (mul_pos px py)]
  rcases le_total x (Real.exp (-(t^2))) with le|gt
  · rw [max_eq_right le]
    exact (mul_le_mul_of_nonneg_left by' (Real.exp_pos _).le).trans (small D (le_max_right _ _))
  · rcases le_total y (Real.exp (-(t^2))) with le|ge
    · rw [max_eq_right le,mul_comm]
      exact (mul_le_mul_of_nonneg_left bx (Real.exp_pos _).le).trans (small C (le_max_left _ _))
    · rw [max_eq_left gt,max_eq_left ge]
      exact bp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E}

theorem ray_majorization (hK : Body K) (f1 : FiniteType f) (g1 : FiniteType g)
    (prod : ∀ v, exponentialTransform K v = f v * g v) (u : E)
    {S : Set ℂ} (hc : IsCompact S) (hs : ∀ z ∈ S, 0 ≤ z.re)
    {s : ℕ → Scales} (esc : Scales.Escapes s) :
    ∀ᶠ n in atTop, ∀ z ∈ S, logMean (s n) f (z • axis u) + logMean (s n) g (z • axis u) ≤
      (s n).avg (fun t => volume.real K / t) + z.re * hK.support 0 u := by
  have hc' := hc.image (continuous_id.smul (continuous_const (y := axis u)))
  obtain ⟨C,_,cf⟩ := f1.envelope hc'
  obtain ⟨D,_,dg⟩ := g1.envelope hc'
  obtain ⟨M,hm⟩ := hc.exists_bound_of_continuousOn
    (Complex.continuous_re.mul (continuous_const (y := hK.support 0 u))).continuousOn
  filter_upwards [esc 1,esc (max C D + M)] with n hn hn'
  intro z hz
  have mem : z • axis u ∈ (fun x : ℂ => x • axis u) '' S := ⟨z,hz,rfl⟩
  unfold logMean
  rw [← Scales.add,← (s n).const (z.re * hK.support 0 u),← Scales.add]
  apply Scales.mono
  intro i hi
  let t := (s n).t i
  have ht := (s n).pos i
  refine product_cut ht measureReal_nonneg
    (cf _ mem _ (hn i hi)) (dg _ mem _ (hn i hi)) ?_ ?_
  · rw [← norm_mul,← prod,Real.exp_add,mul_comm (Real.exp (volume.real K))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp (volume.real K)))
      (Real.exp_pos _).le)
    apply norm_setIntegral_le_of_norm_le_const hK.compact.measure_lt_top
    intro x hx
    rw [Complex.norm_exp,Real.exp_le_exp]
    change ((t : ℂ) * (z * (⟪u,x⟫ : ℂ))).re ≤ t * (z.re * hK.support 0 u)
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]
    apply mul_le_mul_of_nonneg_left _ ht.le
    apply mul_le_mul_of_nonneg_left _ (hs z hz)
    simpa [Body.support] using hK.le_support 0 u hx
  · have b : ‖z.re * hK.support 0 u‖ ≤ M := hm z hz
    rw [Real.norm_eq_abs,abs_le] at b
    linarith only [b.1,hn' i hi]

end Matheron.Liu
