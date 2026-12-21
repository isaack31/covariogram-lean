import TiltSupport
import Mathlib.MeasureTheory.Integral.Prod

/-! Marginal errors control the mean for two independent tilts.
The parameters may escape to infinity at different rates. -/

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)

open Matheron.Boundary
variable {D E : Set X} {u v : X} {F : X × X → ℝ} {a : ℝ}

def weight (u x : X) := Real.exp ⟪u,x⟫

def mean (D E : Set X) (u v : X) (F : X × X → ℝ) :=
  (∫ z in D ×ˢ E, weight u z.1 * weight v z.2 * F z) / (laplace D u * laplace E v)

theorem weight_int (b : Body D) (u : X) : IntegrableOn (weight u) D :=
  (show Continuous (weight u) by unfold weight; fun_prop).continuousOn.integrableOn_compact b.compact

theorem pair_int {f g : X → ℝ} (hf : IntegrableOn f D) (hg : IntegrableOn g E) :
    IntegrableOn (fun z : X × X => f z.1 * g z.2) (D ×ˢ E) := by
  rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict]
  exact Integrable.mul_prod hf hg

theorem pair_eq (D E : Set X) (f g : X → ℝ) :
    (∫ z in D ×ˢ E, f z.1 * g z.2) = (∫ x in D, f x) * ∫ y in E, g y := by
  rw [Measure.volume_eq_prod,setIntegral_prod_mul]

theorem mean_le (d : Body D) (e : Body E) (u v : X)
    (hi : IntegrableOn (fun z : X × X => weight u z.1 * weight v z.2 * F z) (D ×ˢ E))
    (le : ∀ x ∈ D, ∀ y ∈ E, F (x,y) ≤ a) : mean D E u v F ≤ a := by
  have int := pair_int (weight_int d u) (weight_int e v)
  rw [mean,div_le_iff₀ (mul_pos (d.laplace_pos _) (e.laplace_pos _)),mul_comm a]
  have id : laplace D u * laplace E v = ∫ z in D ×ˢ E, weight u z.1 * weight v z.2 :=
    (pair_eq D E (weight u) (weight v)).symm
  rw [id,← integral_mul_const]
  exact setIntegral_mono_on hi (int.mul_const _) (d.compact.prod e.compact).measurableSet
    fun z hz => mul_le_mul_of_nonneg_left (le _ hz.1 _ hz.2)
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

def Vanishing (D : Set X) (u : X) (f : X → ℝ) :=
  IntegrableOn f D ∧ Tendsto (tiltedMean D u f) atTop (𝓝 0)

theorem Vanishing.scale {f : X → ℝ} (h : Vanishing D u f) (c : ℝ) :
    Vanishing D u (fun x => c * f x) := by
  refine ⟨h.1.const_mul _,?_⟩
  have lim := h.2.const_mul c
  rw [mul_zero] at lim
  refine lim.congr (fun t => ?_)
  simp only [tiltedMean,← mul_div_assoc,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring

private theorem compare (d : Body D) (e : Body E) {f g : X → ℝ} {r : ℝ}
    (if' : IntegrableOn f D) (ig : IntegrableOn g E)
    (bd : ∀ x ∈ D, ∀ y ∈ E, |F (x,y) - a| ≤ r + f x + g y) (s t : ℝ)
    (hi : IntegrableOn (fun z : X × X => weight (s • u) z.1 * weight (t • v) z.2 * F z)
      (D ×ˢ E)) :
    |mean D E (s • u) (t • v) F - a| ≤ r + tiltedMean D u f s + tiltedMean E v g t := by
  let p := weight (s • u)
  let q := weight (t • v)
  have cp : Continuous p := by unfold p weight; fun_prop
  have cq : Continuous q := by unfold q weight; fun_prop
  let W := fun z : X × X => p z.1 * q z.2
  have iw : IntegrableOn W (D ×ˢ E) := pair_int (weight_int d _) (weight_int e _)
  have ps := d.laplace_pos (s • u)
  have qs := e.laplace_pos (t • v)
  have w : (∫ z in D ×ˢ E, W z) = laplace D (s • u) * laplace E (t • v) := pair_eq D E p q
  let f' (x : X) := p x * f x
  let g' (y : X) := q y * g y
  have i₁ := pair_int (show IntegrableOn f' D from
    if'.continuousOn_mul cp.continuousOn d.compact) (weight_int e (t • v))
  have i₂ := pair_int (weight_int d (s • u)) (show IntegrableOn g' E from
    ig.continuousOn_mul cq.continuousOn e.compact)
  have i₀ : IntegrableOn (fun z => W z * r + f' z.1 * q z.2) (D ×ˢ E) := (iw.mul_const r).add i₁
  have est : ‖∫ z in D ×ˢ E, W z * F z - W z * a‖ ≤
      ∫ z in D ×ˢ E, W z * r + f' z.1 * q z.2 + p z.1 * g' z.2 := by
    refine norm_integral_le_of_norm_le (((iw.mul_const r).add i₁).add i₂) ?_
    filter_upwards [ae_restrict_mem (d.compact.prod e.compact).measurableSet] with z hz
    have pos : 0 ≤ W z := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg pos]
    refine (mul_le_mul_of_nonneg_left (bd _ hz.1 _ hz.2) pos).trans_eq ?_
    unfold W f' g'
    ring
  rw [Real.norm_eq_abs,integral_sub hi (iw.mul_const a),
    integral_add i₀ i₂,integral_add (iw.mul_const r) i₁,
    integral_mul_const,integral_mul_const,w,pair_eq D E f' q,pair_eq D E p g'] at est
  change |(∫ z in D ×ˢ E, W z * F z) / (laplace D (s • u) * laplace E (t • v)) - a| ≤
    r + (∫ x in D, f' x) / laplace D (s • u) + (∫ y in E, g' y) / laplace E (t • v)
  have frac (x b : ℝ) (pb : 0 < b) : x / b - a = (x-b*a) / b := by field_simp
  rw [frac _ _ (mul_pos ps qs),abs_div,abs_of_pos (mul_pos ps qs),
    div_le_iff₀ (mul_pos ps qs)]
  change |(∫ z in D ×ˢ E, W z * F z) - _ * a| ≤ _ * r +
    (∫ x in D, f' x) * laplace E (t • v) + laplace D (s • u) * (∫ y in E, g' y) at est
  refine est.trans_eq ?_
  field_simp

theorem mean_limit (d : Body D) (e : Body E)
    (hi : ∀ s t, IntegrableOn (fun z : X × X => weight s z.1 * weight t z.2 * F z) (D ×ˢ E))
    (control : ∀ ε : ℝ, 0 < ε → ∃ f g : X → ℝ, Vanishing D u f ∧ Vanishing E v g ∧
      ∀ x ∈ D, ∀ y ∈ E, |F (x,y)-a| ≤ ε + f x + g y)
    {ι : Type*} {L : Filter ι} {ρ σ : ι → ℝ} (p : Tendsto ρ L atTop) (q : Tendsto σ L atTop) :
    Tendsto (fun t => mean D E (ρ t • u) (σ t • v) F) L (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨f,g,hf,hg,bd⟩ := control (ε/2) (half_pos he)
  have lim := ((tendsto_const_nhds (x := ε/2)).add (hf.2.comp p)).add (hg.2.comp q)
  filter_upwards [lim.eventually (gt_mem_nhds (show ε/2+0+0 < ε by linarith))] with t ht
  rw [Real.dist_eq]
  exact (compare d e hf.1 hg.1 bd (ρ t) (σ t) (hi _ _)).trans_lt ht

theorem diagonal_limit (d : Body D) (e : Body E)
    (hi : ∀ s t, IntegrableOn (fun z : X × X => weight s z.1 * weight t z.2 * F z) (D ×ˢ E))
    (control : ∀ ε : ℝ, 0 < ε → ∃ f g : X → ℝ, Vanishing D u f ∧ Vanishing E v g ∧
      ∀ x ∈ D, ∀ y ∈ E, |F (x,y)-a| ≤ ε + f x + g y) :
    Tendsto (fun t : ℝ => mean D E (t • u) (t • v) F) atTop (𝓝 a) :=
  mean_limit d e hi control tendsto_id tendsto_id

end Matheron.DoubleTilt
