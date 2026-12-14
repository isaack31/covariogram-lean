import Kernel
import CapPolar
import ConeCells
import PhysicalField
import StripIntegrals

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.Caps
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E}

private theorem decay {a s : ℝ} (ha : 0 < a) :
    s * Real.exp (-(2*a)*s) ≤ a⁻¹ * Real.exp (-a*s) := by
  rw [show -(2*a)*s = -(a*s) + -a*s by ring, Real.exp_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),inv_mul_eq_div,
    le_div_iff₀ ha,mul_comm]
  linarith [Real.add_one_le_exp (a*s)]

/-- Integrate by parts at a fixed physical point. This keeps the depth
exponential in the bound and avoids differentiating any cap integral. -/
theorem kernel_parts (b : Cutoff) (hb : b.rOut < 1 / 2) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (s M : ℝ), 0 ≤ s → 0 ≤ M →
      ∀ (G g : ℝ → ℝ), Continuous g → (∀ r, HasDerivAt G (g r) r) →
        (∀ r ∈ Icc (0:ℝ) 1, |G r| ≤ M) →
          |depthKernel (fun r => b r * g r) s| ≤ (C * Real.exp (-a*s)) * M := by
  let a := (1/2-b.rOut)/2
  have ha : 0 < a := by unfold a; linarith
  have db : ContDiff ℝ 1 (fun r => b r) := b.contDiff
  have cd := db.continuous_deriv le_rfl
  obtain ⟨L,bd⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    cd.continuousOn
  refine ⟨a,|L|+1+a⁻¹,ha,by positivity,fun s M hs hm G g cg der bG => ?_⟩
  let f := fun r : ℝ => b r * r * Real.exp (-r*s)
  let d := fun r : ℝ => (deriv b r * r + b r - b r * r * s) * Real.exp (-r*s)
  have diff (r) : HasDerivAt f (d r) r := by
    have h := (((db.differentiable one_ne_zero r).hasDerivAt.mul
      (hasDerivAt_id' r))).mul (((hasDerivAt_id' r).neg.mul_const s).exp)
    convert h using 1
    dsimp [d]
    ring
  have hf : Continuous d := by unfold d; fun_prop
  have sm (r : ℝ) (hr : r < 2*a) : b r = 0 := by
    apply b.zero_of_le_dist
    rw [Real.dist_eq]
    unfold a at hr
    exact le_trans (by linarith) (neg_le_abs _)
  have f0 : f 0 = 0 := by simp [f]
  have f1 : f 1 = 0 := by
    have h : b 1 = 0 := b.zero_of_le_dist (by rw [Real.dist_eq]; norm_num; linarith)
    simp [f,h]
  have eq : depthKernel (fun r => b r * g r) s = ∫ r in (0:ℝ)..1, f r * g r := by
    apply intervalIntegral.integral_congr
    intro r _
    dsimp [f]
    ring
  rw [eq,intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun r _ => diff r)
    (fun r _ => der r) (hf.intervalIntegrable _ _) (cg.intervalIntegrable _ _),
    f0,f1,zero_mul,zero_mul,sub_zero,zero_sub,abs_neg,← Real.norm_eq_abs]
  let R := (|L|+1+a⁻¹) * Real.exp (-a*s)
  have hR : 0 ≤ R := by unfold R; positivity
  have estimate (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : |d r| ≤ R := by
    by_cases h : r < 2*a
    · have h' : (fun r => b r) =ᶠ[𝓝 r] (fun _ => (0:ℝ)) :=
        (gt_mem_nhds h).mono fun y hy => sm y hy
      have z : deriv b r = 0 := h'.deriv_eq.trans (deriv_const r 0)
      simpa [d,sm _ h,z] using hR
    have small : Real.exp (-r*s) ≤ Real.exp (-(2*a)*s) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hs)
    have small' : Real.exp (-r*s) ≤ Real.exp (-a*s) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hs)
    have t : |deriv b r * r| ≤ |L| := by
      rw [abs_mul,abs_of_nonneg hr.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hr.2).trans
        ((bd r hr).trans (le_abs_self L))
    have y : |b r * r * s| ≤ s := by
      rw [abs_mul,abs_mul,abs_of_nonneg hr.1,abs_of_nonneg b.nonneg,abs_of_nonneg hs]
      exact mul_le_of_le_one_left hs ((mul_le_of_le_one_left hr.1 b.le_one).trans hr.2)
    have h1 := (abs_add_le (deriv b r * r) (b r)).trans
      (add_le_add t (show |b r| ≤ 1 by rw [abs_of_nonneg b.nonneg];exact b.le_one))
    unfold d
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add h1 y))
      (Real.exp_pos _).le).trans ?_
    unfold R
    rw [add_mul _ s,add_mul _ a⁻¹]
    exact add_le_add (mul_le_mul_of_nonneg_left small' (add_nonneg (abs_nonneg L) zero_le_one))
      ((mul_le_mul_of_nonneg_left small hs).trans (decay ha))
  calc
    _ ≤ ∫ _ in (0:ℝ)..1, R * M := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ intervalIntegrable_const
      filter_upwards with r hr
      have i : r ∈ Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (estimate _ i) (bG _ i) (abs_nonneg _) hR
    _ = _ := by rw [intervalIntegral.integral_const,sub_zero,one_smul]

variable {ζ : C(E,ℝ)} {D : C(E,E)}

/-- The ray in frequency space can start at any translated origin. -/
def shifted (D : C(E,E)) (b : Cutoff) (t : ℝ) (u ξ : E) (s : ℝ) : ℝ :=
  depthKernel (fun r => b r * ⟪D (t • (r • u) + ξ),u⟫) s

theorem shifted_continuous (D : C(E,E)) (b : Cutoff) (t : ℝ) (u ξ : E) :
    Continuous (shifted D b t u ξ) := by
  have cb : Continuous (fun r => b r) := b.continuous
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s r => b r * ⟪D (t • (r • u) + ξ),u⟫ * (r * Real.exp (-r*s)))
    (by unfold Function.uncurry; fun_prop) 0 1

private theorem line_deriv (der : ∀ x, HasFDerivAt ζ (innerSL ℝ (D x)) x)
    {t : ℝ} (ht : 0 < t) (u ξ : E) (r : ℝ) :
    HasDerivAt (fun z : ℝ => t⁻¹ * ζ (t • (z • u) + ξ)) ⟪D (t • (r • u) + ξ),u⟫ r := by
  have h := ((((hasDerivAt_id' r).smul_const u).const_smul t).add_const ξ)
  rw [one_smul] at h
  have g := ((der _).comp_hasDerivAt r h).const_mul t⁻¹
  change HasDerivAt _ (t⁻¹ * ⟪D (t • (r • u) + ξ),t • u⟫) r at g
  rwa [real_inner_smul_right,inv_mul_cancel_left₀ ht.ne'] at g

/-- A common exponential modulus for shifts of the frequency origin
and changes of direction. No derivative of the field is required. -/
theorem shifted_difference (der : ∀ x, HasFDerivAt ζ (innerSL ℝ (D x)) x)
    {R : ℝ} (bound : ∀ x, ‖D x‖ ≤ R) (b : Cutoff) (hb : b.rOut < 1 / 2) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ u v ξ : E, ∀ s : ℝ, 0 ≤ s →
      |shifted D b t u ξ s - shifted D b t v 0 s| ≤
        C * Real.exp (-a*s) * (‖u-v‖ + t⁻¹ * ‖ξ‖) := by
  obtain ⟨a,c,ha,hc,ibp⟩ := kernel_parts b hb
  have rp : 0 ≤ R := (norm_nonneg _).trans (bound 0)
  have lip : LipschitzWith ⟨R,rp⟩ ζ := by
    refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun x => (der x).differentiableAt) fun x => ?_
    change ‖fderiv ℝ ζ x‖ ≤ R
    rw [(der x).fderiv,innerSL_apply_norm]
    exact bound x
  refine ⟨a,c*(R+1),ha,by positivity,fun t ht u v ξ s hs => ?_⟩
  let G := fun r : ℝ => t⁻¹ * ζ (t • (r • u) + ξ) - t⁻¹ * ζ (t • (r • v) + 0)
  let g := fun r : ℝ => ⟪D (t • (r • u) + ξ),u⟫ - ⟪D (t • (r • v) + 0),v⟫
  let M := ‖u-v‖ + t⁻¹ * ‖ξ‖
  have mp : 0 ≤ M := by unfold M; positivity
  have cb : Continuous (fun r => b r) := b.continuous
  have hi (w z : E) : IntervalIntegrable (fun r : ℝ =>
      b r * ⟪D (t • (r • w) + z),w⟫ * (r * Real.exp (-r*s))) volume 0 1 :=
    (show Continuous _ by fun_prop).intervalIntegrable _ _
  have eq : shifted D b t u ξ s - shifted D b t v 0 s =
      depthKernel (fun r => b r * g r) s := by
    unfold shifted depthKernel
    rw [← intervalIntegral.integral_sub (hi _ _) (hi _ _)]
    simp only [g,mul_sub,sub_mul]
  rw [eq,show c*(R+1)*Real.exp (-a*s)*M = c*Real.exp (-a*s)*((R+1)*M) by ring]
  refine ibp _ _ hs (mul_nonneg (by positivity) mp) G g (by unfold g; fun_prop)
    (fun r => (line_deriv der ht u ξ r).sub (line_deriv der ht v 0 r)) ?_
  intro r hr
  have e := lip.dist_le_mul (t • (r • u) + ξ) (t • (r • v) + 0)
  rw [Real.dist_eq,dist_eq_norm,add_zero,add_sub_right_comm,← smul_sub,← smul_sub] at e
  have d := norm_add_le (t • r • (u-v)) ξ
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
    Real.norm_eq_abs,abs_of_nonneg hr.1] at d
  have l := d.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) hr.2) ht.le) _)
  unfold G
  rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr ht),add_zero]
  refine (mul_le_mul_of_nonneg_left (e.trans (mul_le_mul_of_nonneg_left l rp))
    (inv_pos.mpr ht).le).trans ?_
  change t⁻¹ * (R * (t * ‖u-v‖ + ‖ξ‖)) ≤ _
  rw [mul_left_comm, mul_add t⁻¹, inv_mul_cancel_left₀ ht.ne']
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) mp

end Matheron.Caps

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal Pointwise
noncomputable section
namespace Matheron.Surface
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
local notation "P" => V × ℝ
variable {K : Set (EuclideanSpace ℝ (Fin n))}

open Caps

private theorem swap_cutoff (hK : Body K) {X : V → ℝ} (hi : IntegrableOn X K volume)
    (f : V → ℝ → ℝ) (cf : Continuous (Function.uncurry f)) :
    (∫ x in K, X x * ∫ r in (0:ℝ)..1, f x r) =
      ∫ r in (0:ℝ)..1, ∫ x in K, X x * f x r := by
  let : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have i : Integrable (fun z : V × ℝ => X z.1)
      ((volume.restrict K).prod (volume.restrict (Icc 0 1))) :=
    (show Integrable X (volume.restrict K) from hi).comp_fst _
  rw [Measure.prod_restrict] at i
  have j : Integrable (Function.uncurry fun x r => X x * f x r)
      ((volume.restrict K).prod (volume.restrict (Icc 0 1))) := by
    rw [Measure.prod_restrict]
    exact IntegrableOn.mul_continuousOn (g := fun z : V × ℝ => X z.1) i cf.continuousOn
      (hK.compact.prod isCompact_Icc)
  simp_rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  exact integral_integral_swap j

variable {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {D : C(EuclideanSpace ℝ (Fin n),EuclideanSpace ℝ (Fin n))}
namespace PhysicalField

def component (F : PhysicalField K p D) (u x : V) := ∑ i, u i * F.X i x

theorem component_integrable (F : PhysicalField K p D) (hK : Body K) (u : V) :
    IntegrableOn (F.component u) K volume := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.compact.measure_lt_top.ne
  exact integrable_finsetSum _ fun i _ =>
    ((Lp.memLp (F.X i)).integrable (by norm_num)).const_mul _

theorem component_tilt (F : PhysicalField K p D) (hK : Body K) (u η : V) :
    (∫ x in K, F.component u x * Tilt η x) = laplace K η * ⟪D η,u⟫ := by
  rw [← F.projection hK η u,mean,mul_div_cancel₀ _ (hK.laplace_pos η).ne']
  apply integral_congr_ae
  filter_upwards with x
  rw [component,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- An exponential test shifts the ray of the Fourier mean. This identity
is exact at every scale, before any choice of cells. -/
theorem shifted_moment (F : PhysicalField K p D) (hK : Body K) (c u ξ : V)
    (t : ℝ) (b : Cutoff) :
    (∫ x in K, F.component u x * (Real.exp (⟪ξ,x-c⟫) * depthKernel b (t * depth hK u x))) =
      ∫ x in K, Real.exp (⟪ξ,x-c⟫) * shifted D b t u ξ (t * depth hK u x) := by
  let f := fun (x : V) (r : ℝ) =>
    Real.exp (⟪ξ,x-c⟫) * (b r * (r * Real.exp (-r * (t * depth hK u x))))
  let d := fun r : ℝ => ⟪D (t • (r • u) + ξ),u⟫
  let g := fun (x : V) (r : ℝ) => f x r * d r
  have cb : Continuous (fun r => b r) := b.continuous
  have cf : Continuous (Function.uncurry f) := by unfold Function.uncurry f depth; fun_prop
  have cg : Continuous (Function.uncurry g) := by unfold Function.uncurry g f d depth; fun_prop
  have one : IntegrableOn (fun _ : V => (1:ℝ)) K volume :=
    integrableOn_const hK.compact.measure_lt_top.ne
  have e (x) : Real.exp (⟪ξ,x-c⟫) * shifted D b t u ξ (t * depth hK u x) =
      1 * ∫ r in (0:ℝ)..1, g x r := by
    rw [one_mul,shifted,depthKernel,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp [g,f,d];ring
  have aeq (x : V) : Real.exp (⟪ξ,x-c⟫) * depthKernel b (t * depth hK u x) =
      ∫ r in (0:ℝ)..1, f x r := by
    rw [depthKernel,← intervalIntegral.integral_const_mul]
  simp_rw [e,aeq]
  rw [swap_cutoff hK (F.component_integrable hK u) f cf,swap_cutoff hK one g cg]
  apply intervalIntegral.integral_congr
  intro r _
  let a := Real.exp (-⟪ξ,c⟫ - r*t*hK.support 0 u) * (b r * r)
  have ex (x : V) : f x r = a * Tilt (t • (r • u) + ξ) x := by
    dsimp [f,a,Tilt,depth]
    rw [inner_sub_right,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    calc
      _ = Real.exp ((⟪ξ,x⟫ - ⟪ξ,c⟫) + -r * (t * (hK.support 0 u - ⟪u,x⟫))) * (b r * r) := by
        rw [Real.exp_add];ring
      _ = _ := by
        rw [show (⟪ξ,x⟫ - ⟪ξ,c⟫) + -r * (t * (hK.support 0 u - ⟪u,x⟫)) =
          -⟪ξ,c⟫ - r*t*hK.support 0 u + (t * (r * ⟪u,x⟫) + ⟪ξ,x⟫) by ring,Real.exp_add];ring
  simp only [g,one_mul,ex]
  simp_rw [mul_left_comm (F.component u _) a, mul_assoc a]
  rw [integral_const_mul,integral_const_mul,F.component_tilt hK,integral_mul_const]
  rfl

end PhysicalField

namespace PhysicalField
variable (F : PhysicalField K p D) (hK : Body K)

/-- Before multiplying by an angular test, the two terms in a cell
depend only on the chosen direction and its supporting plane. -/
def residual (b : Cutoff) (t : ℝ) (u x : V) :=
  F.component u x * depthKernel b (t * depth hK u x) -
    shifted D b t u 0 (t * depth hK u x)

theorem residual_integrable (b : Cutoff) (t : ℝ) (u : V) :
    IntegrableOn (F.residual hK b t u) K volume := by
  have d : Continuous (fun x => t * depth hK u x) := by unfold depth; fun_prop
  exact ((F.component_integrable hK u).mul_continuousOn
    ((depth_regular b).1.comp d).continuousOn hK.compact).sub
      (((shifted_continuous D b t u 0).comp d).continuousOn.integrableOn_compact hK.compact)

theorem residual_moment (b : Cutoff) (t : ℝ) (c u ξ : V) :
    (∫ x in K, Real.exp (contrast c ξ x) * F.residual hK b t u x) =
      ∫ x in K, Real.exp (contrast c ξ x) * (shifted D b t u ξ (t * depth hK u x) -
        shifted D b t u 0 (t * depth hK u x)) := by
  have d : Continuous (fun x => t * depth hK u x) := by unfold depth; fun_prop
  have ce : Continuous (fun x => Real.exp ⟪ξ,x-c⟫) := by fun_prop
  have j (z : V) := (ce.mul ((shifted_continuous D b t u z).comp d)).continuousOn.integrableOn_compact
    hK.compact (μ := volume)
  have i := (F.component_integrable hK u).mul_continuousOn
    (ce.mul ((depth_regular b).1.comp d)).continuousOn hK.compact
  simp only [contrast,residual,mul_sub,mul_left_comm (Real.exp ⟪ξ,_-c⟫) (F.component u _)]
  erw [integral_sub i (j 0),integral_sub (j ξ) (j 0)]
  exact congrArg (· - _) (F.shifted_moment hK c u ξ t b)

/-- Every exponential with slope in a fixed small multiple of the
polar is an admissible test. The estimate is uniform over the patch. -/
theorem exponential_comparison {ζ : C(V,ℝ)} (der : ∀ x, HasFDerivAt ζ (innerSL ℝ (D x)) x)
    {R : ℝ} (bound : ∀ x, ‖D x‖ ≤ R) {c : V} (hc : c ∈ interior K)
    (b : Cutoff) (hb : b.rOut < 1 / 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Q : Patch hK, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t : ℝ in atTop, ∀ a ∈ Q.graph, ∀ ξ : V, Polar (cap hK a.2 t⁻¹) c ξ →
        |∫ x in K, Real.exp (δ * contrast c ξ x) * F.residual hK b t a.2 x| ≤
          ε * volume.real (cap hK a.2 t⁻¹) := by
  obtain ⟨r,C,hr,hC,cmp⟩ := shifted_difference der bound b hb
  let δ := r/4
  have pd : 0 < δ := by unfold δ; positivity
  obtain ⟨L,hL,m⟩ := exponential_mass hK (half_pos hr)
  refine ⟨δ,pd,fun Q ε he => ?_⟩
  let B := Real.exp δ * C * δ
  have pb : 0 < B := by unfold B; positivity
  filter_upwards [eventually_gt_atTop 0,tendsto_inv_atTop_nhdsGT_zero.eventually
    (Q.small_slope hc (show 0 < ε/(B*L) by positivity))] with t ht small
  intro a ma ξ pol
  let u := a.2
  let f := fun x => Real.exp (-(r/2) * (t * depth hK u x))
  have cf : Continuous f := by unfold f depth; fun_prop
  have eq (x) : δ * contrast c ξ x = contrast c (δ • ξ) x := (real_inner_smul_left _ _ _).symm
  simp_rw [eq]
  rw [F.residual_moment,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x in K, (B * (t⁻¹ * ‖ξ‖)) * f x := by
      refine norm_integral_le_of_norm_le
        ((cf.continuousOn.integrableOn_compact hK.compact).const_mul _) ?_
      filter_upwards [ae_restrict_mem hK.compact.measurableSet] with x hx
      let s := t * depth hK u x
      have sn : 0 ≤ s := mul_nonneg ht.le (depth_nonneg hK u hx)
      have l := cmp t ht u u (δ • ξ) s sn
      rw [sub_self,norm_zero,zero_add,norm_smul,Real.norm_of_nonneg pd.le] at l
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),← eq]
      have h := (le_abs_self _).trans (pol.growth ht hx)
      have g : Real.exp (δ * contrast c ξ x) * Real.exp (-r*s) ≤ Real.exp δ * f x := by
        unfold f
        rw [← Real.exp_add,← Real.exp_add]
        apply Real.exp_le_exp.mpr
        change _ ≤ δ + -(r/2)*s
        have k : contrast c ξ x ≤ 1 + 2*s := h
        unfold δ
        linarith only [mul_le_mul_of_nonneg_left k hr.le]
      refine (mul_le_mul_of_nonneg_left l (Real.exp_pos _).le).trans ?_
      unfold B
      apply le_trans _ (le_of_eq (show Real.exp δ * f x * (C * (t⁻¹ * (δ * ‖ξ‖))) =
        Real.exp δ * C * δ * (t⁻¹ * ‖ξ‖) * f x by ring))
      apply le_trans _ (mul_le_mul_of_nonneg_right g (by positivity))
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (m u t ht) (by positivity)).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      linarith only [(lt_div_iff₀ (mul_pos pb hL)).mp (small _ ma _ pol)]

end PhysicalField

end Matheron.Surface
