import PlaneTests
import NormalShift
import NormalKernel

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal Pointwise
noncomputable section
namespace Matheron.Caps
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E}

variable {D : C(E,E)} {R : ℝ}

private theorem domination (b : Cutoff) (g f : ℝ → ℝ) (cf : Continuous f)
    (hg : ∀ r ∈ Icc (0:ℝ) 1, |g r| ≤ R) (hf : ∀ r ∈ Icc (0:ℝ) 1, 0 ≤ f r) :
    |∫ r in (0:ℝ)..1, b r * g r * f r| ≤ R * ∫ r in (0:ℝ)..1, b r * f r := by
  have cb : Continuous (fun r => b r) := b.continuous
  rw [← Real.norm_eq_abs,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
    ((continuous_const.mul (cb.mul cf)).intervalIntegrable _ _)
  filter_upwards with r hr
  have m : r ∈ Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg b.nonneg,abs_of_nonneg (hf r m),
    mul_left_comm R,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg _ m) b.nonneg)
    (hf r m)

theorem shifted_bound (bd : ∀ x, ‖D x‖ ≤ R) (b : Cutoff) (t : ℝ) {u : E}
    (hu : ‖u‖ = 1) (s : ℝ) : |shifted D b t u 0 s| ≤ R * depthKernel b s := by
  refine domination b (fun r => ⟪D (t • (r • u)+0),u⟫)
    (fun r => r * Real.exp (-r*s)) (by fun_prop) (fun r _ => ?_)
    (fun r hr => mul_nonneg hr.1 (Real.exp_pos _).le)
  exact (abs_real_inner_le_norm _ _).trans (by rw [hu,mul_one];exact bd _)

private theorem depth_order (bd : ∀ x, ‖D x‖ ≤ R) (b : Cutoff) (t : ℝ) {u : E}
    (hu : ‖u‖ = 1) {s q : ℝ} (le : s ≤ q) :
    |shifted D b t u 0 s - shifted D b t u 0 q| ≤ R * |depthKernel b s - depthKernel b q| := by
  let f := fun (s r : ℝ) => r * Real.exp (-r*s)
  let g := fun r : ℝ => ⟪D (t • (r • u)+0),u⟫
  have cf (s) : Continuous (f s) := by unfold f;fun_prop
  have cg : Continuous g := by unfold g;fun_prop
  have cb : Continuous (fun r => b r) := b.continuous
  have i (s) : IntervalIntegrable (fun r => b r * g r * f s r) volume 0 1 :=
    ((cb.mul cg).mul (cf s)).intervalIntegrable _ _
  have j (s) : IntervalIntegrable (fun r => b r * f s r) volume 0 1 :=
    (cb.mul (cf s)).intervalIntegrable _ _
  rw [abs_of_nonneg (sub_nonneg.mpr ((Matheron.Surface.depth_regular b).2.2.1 le))]
  unfold shifted depthKernel
  change |(∫ r in (0:ℝ)..1, b r * g r * f s r) - ∫ r in (0:ℝ)..1, b r * g r * f q r| ≤
    R * ((∫ r in (0:ℝ)..1, b r * f s r) - ∫ r in (0:ℝ)..1, b r * f q r)
  rw [← intervalIntegral.integral_sub (i s) (i q),← intervalIntegral.integral_sub (j s) (j q)]
  simp_rw [← mul_sub]
  refine domination b g (fun r => f s r - f q r) ((cf s).sub (cf q))
    (fun r _ => ?_) (fun r hr => ?_)
  · unfold g
    exact (abs_real_inner_le_norm _ _).trans (by rw [hu,mul_one];exact bd _)
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left le (neg_nonpos.mpr hr.1))) hr.1)

/-- The reference frequency can diverge arbitrarily fast compared
with the approach of the normals. -/
theorem moving_kernel {ζ : C(E,ℝ)} (der : ∀ x, HasFDerivAt ζ (innerSL ℝ (D x)) x)
    (bd : ∀ x, ‖D x‖ ≤ R) (b : Cutoff) (hb : b.rOut < 1 / 2)
    {t q : ℕ → ℝ} {v : ℕ → E} {s : ℝ} {u : E}
    (pos : ∀ j, 0 < t j) (hs : 0 ≤ s) (hu : ∀ j, ‖v j‖ = 1)
    (lv : Tendsto v atTop (𝓝 u)) (lq : Tendsto q atTop (𝓝 s)) :
    Tendsto (fun j => shifted D b (t j) (v j) 0 (q j) - shifted D b (t j) u 0 s)
      atTop (𝓝 0) := by
  obtain ⟨a,C,_,_,cmp⟩ := shifted_difference der bd b hb
  have g := (((Matheron.Surface.depth_regular b).1.continuousAt.tendsto.comp lq).sub
    (tendsto_const_nhds (x := depthKernel b s))).abs.const_mul R
  have h := (lv.sub (tendsto_const_nhds (x := u))).norm.const_mul (C * Real.exp (-a*s))
  rw [sub_self,abs_zero,mul_zero] at g
  rw [sub_self,norm_zero,mul_zero] at h
  have m := g.add h
  rw [add_zero] at m
  apply squeeze_zero_norm' _ m
  filter_upwards with j
  rw [Real.norm_eq_abs]
  have e := cmp _ (pos j) (v j) u 0 s hs
  rw [norm_zero,mul_zero,add_zero] at e
  refine (abs_sub_le _ (shifted D b (t j) (v j) 0 s) _).trans (add_le_add ?_ e)
  rcases le_total (q j) s with l|l
  · exact depth_order bd b _ (hu j) l
  · simpa only [Function.comp_apply,abs_sub_comm] using depth_order bd b (t j) (hu j) l

end Matheron.Caps

namespace Matheron.Surface
open Tails
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
local notation "P" => V × ℝ
variable {K : Set (EuclideanSpace ℝ (Fin n))}

variable {hK : Body K}
namespace BoundaryFrame
variable (B : BoundaryFrame hK)

open Caps PhysicalField

def compared (D : C(V,V)) (b : Cutoff) (ψ : C(V,ℝ)) (t : ℝ)
    (M : S × ℝ → P) (z : S × ℝ) :=
  B.weight t⁻¹ z * (ψ (M z).1 * shifted D b t (M z).1 0 (M z).2)

theorem compared_true (D : C(V,V)) (b : Cutoff) (ψ : C(V,ℝ)) (t : ℝ) (z : S × ℝ) :
    B.compared D b ψ t B.projection z = B.weight t⁻¹ z * B.normalKernel D b ψ t z := by
  simp only [compared,normalKernel,projection,shifted,add_zero]

theorem compared_meas (D : C(V,V)) (b : Cutoff) (ψ : C(V,ℝ)) (t : ℝ)
    {M : S × ℝ → P} (m : Measurable M) : Measurable (B.compared D b ψ t M) :=
  (B.weight_meas _).mul ((ψ.continuous.measurable.comp m.fst).mul
    ((joint D b t).measurable.comp m))

variable {D : C(EuclideanSpace ℝ (Fin n),EuclideanSpace ℝ (Fin n))} {R : ℝ}

theorem compared_bound (bd : ∀ x, ‖D x‖ ≤ R) (b : Cutoff) (ψ : C(V,ℝ))
    {γ : ℝ} (pγ : 0 < γ) :
    ∃ G : S × ℝ → ℝ, Integrable G B.depths ∧ ∀ t : ℝ, 0 < t →
      ∀ M, B.Admissible γ M → ∀ᵐ z ∂B.depths, ‖B.compared D b ψ t M z‖ ≤ G z := by
  obtain ⟨A,hA⟩ := (isCompact_sphere (0:V) 1).exists_bound_of_continuousOn ψ.continuous.continuousOn
  have p := (norm_nonneg _).trans (bd 0)
  refine ⟨fun z => |A| * (R * scaledKernel b γ z),
    ((B.scaled_integrable b pγ).const_mul _).const_mul _,fun t ht M m => ?_⟩
  have a : ∀ᵐ z ∂B.depths, 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [m.2,a] with z hz hs
  rw [compared,norm_mul,Real.norm_of_nonneg (B.weight_nonneg _ _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (B.weight_le_one (inv_pos.mpr ht) hs)).trans ?_
  rw [norm_mul,Real.norm_eq_abs (shifted _ _ _ _ _ _)]
  exact mul_le_mul ((hA _ (mem_sphere_zero_iff_norm.mpr hz.1)).trans (le_abs_self _))
    ((shifted_bound bd b t hz.1 _).trans (mul_le_mul_of_nonneg_left
      ((depth_regular b).2.2.1 hz.2) p)) (abs_nonneg _) (abs_nonneg _)

theorem compared_limit {ζ : C(V,ℝ)} (der : ∀ x, HasFDerivAt ζ (innerSL ℝ (D x)) x)
    (bd : ∀ x, ‖D x‖ ≤ R) (b : Cutoff) (hb : b.rOut < 1 / 2) (ψ : C(V,ℝ))
    {γ : ℝ} (pγ : 0 < γ) (le : γ ≤ 1) {t : ℕ → ℝ} (pt : ∀ j, 0 < t j)
    {M : ℕ → S × ℝ → P} (m : ∀ j, B.Admissible γ (M j))
    (lim : ∀ᵐ z ∂B.depths, Tendsto (fun j => M j z) atTop (𝓝 (B.projection z))) :
    Tendsto (fun j => (∫ z, B.compared D b ψ (t j) (M j) z ∂B.depths) -
      ∫ z, B.compared D b ψ (t j) B.projection z ∂B.depths) atTop (𝓝 0) := by
  obtain ⟨G,ig,est⟩ := B.compared_bound bd b ψ pγ
  let f := fun j => B.compared D b ψ (t j) (M j)
  let g := fun j => B.compared D b ψ (t j) B.projection
  have mf (j) : Measurable (f j) := B.compared_meas _ _ _ _ (m j).1
  have mg (j) : Measurable (g j) := B.compared_meas _ _ _ _ B.projection_meas
  have ef (j) := est _ (pt j) _ (m j)
  have eg (j) := est _ (pt j) _ (B.admissible le)
  have s : ∀ᵐ z ∂B.depths, 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  have unit : ∀ᵐ z ∂B.depths, ∀ j, ‖(M j z).1‖ = 1 :=
    ae_all_iff.mpr fun j => ((m j).2.mono fun _ h => h.1)
  have l : ∀ᵐ z ∂B.depths, Tendsto (fun j => f j z - g j z) atTop (𝓝 0) := by
    filter_upwards [lim,s,unit] with z hz hs hu
    let u := (B.projection z).1
    let x := fun j => shifted D b (t j) (M j z).1 0 (M j z).2
    let y := fun j => shifted D b (t j) u 0 z.2
    have d : Tendsto (fun j => x j - y j) atTop (𝓝 0) :=
      moving_kernel der bd b hb pt hs.le hu hz.fst_nhds hz.snd_nhds
    have a : Tendsto (fun j => ψ (M j z).1) atTop (𝓝 (ψ u)) :=
      (ψ.continuous.tendsto _).comp hz.fst_nhds
    have c := a.mul d
    rw [mul_zero] at c
    have p : Tendsto (fun j => (ψ (M j z).1 - ψ u) * y j) atTop (𝓝 0) := by
      have e := (a.sub (tendsto_const_nhds (x := ψ u))).abs.mul_const (R * depthKernel b z.2)
      rw [sub_self,abs_zero,zero_mul] at e
      refine squeeze_zero_norm' (.of_forall fun j => ?_) e
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (shifted_bound bd b _ (B.dir_unit z.1) _) (abs_nonneg _)
    have total := c.add p
    rw [add_zero] at total
    have ee := total.norm
    rw [norm_zero] at ee
    refine squeeze_zero_norm' (.of_forall fun j => ?_) ee
    change ‖B.weight (t j)⁻¹ z * (ψ (M j z).1 * x j) -
      B.weight (t j)⁻¹ z * (ψ u * y j)‖ ≤ _
    rw [← mul_sub,norm_mul,Real.norm_of_nonneg (B.weight_nonneg _ _)]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (B.weight_le_one (inv_pos.mpr (pt j)) hs)).trans_eq ?_
    congr 1;ring
  have conv := tendsto_integral_of_dominated_convergence (μ := B.depths)
    (F := fun j z => f j z - g j z) (f := fun _ => 0) (fun z => G z + G z)
    (fun j => ((mf j).sub (mg j)).aestronglyMeasurable) (ig.add ig)
    (fun j => (Filter.Eventually.and (ef j) (eg j)).mono fun _ h =>
      (norm_sub_le _ _).trans (add_le_add h.1 h.2)) l
  rw [integral_zero] at conv
  exact conv.congr fun j => integral_sub (ig.mono' (mf j).aestronglyMeasurable (ef j))
    (ig.mono' (mg j).aestronglyMeasurable (eg j))

end BoundaryFrame

end Matheron.Surface
