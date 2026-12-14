import ConeFan
import NormalProducts

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal Pointwise
noncomputable section
namespace Matheron.Surface
open Tails
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "P" => V × ℝ
variable {K : Set (EuclideanSpace ℝ (Fin n))}

open Caps
variable {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {D : C(EuclideanSpace ℝ (Fin n),EuclideanSpace ℝ (Fin n))}
namespace PhysicalField
variable (F : PhysicalField K p D) (hK : Body K)

/-- The exponentially weighted cost of a bounded discrepancy outside
one fixed enlarged cap and in a small exceptional part of that cap. -/
private theorem sector_cost {r : ℝ} (pr : 0 < r) {η : ℝ} (pe : 0 < η) :
    ∃ T δ : ℝ, 1 ≤ T ∧ 0 < δ ∧ ∀ u : V, ∀ t : ℝ, 0 < t →
      ∀ B : Set V, MeasurableSet B → B ⊆ cap hK u (T*t⁻¹) →
        volume.real B ≤ δ * volume.real (cap hK u (T*t⁻¹)) →
      ∀ w : V → ℝ, (∀ x, |w x| ≤ 2) → (∀ x ∈ cap hK u (T*t⁻¹), x ∉ B → w x = 0) →
      ∃ g : V → ℝ, IntegrableOn g K volume ∧
        (∀ x ∈ K, discount hK r t u x * (w x)^2 ≤ g x) ∧
        (∫ x in K, g x) ≤ η * volume.real (cap hK u t⁻¹) := by
  obtain ⟨L,hL,m⟩ := exponential_mass hK (half_pos pr)
  have lim := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (half_pos pr)))).const_mul (4*L)
  rw [mul_zero] at lim
  obtain ⟨T,pt,small⟩ := ((eventually_ge_atTop 1).and
    (lim.eventually (gt_mem_nhds (half_pos pe)))).exists
  let n := Module.finrank ℝ V
  have pq : 0 < T := by linarith
  let A := Real.exp (-(r/2)*T)
  have pa : 0 < A := Real.exp_pos _
  change 4*L*A < η/2 at small
  let δ := η/2/(4*T^n)
  have pd : 0 < δ := by unfold δ;positivity
  refine ⟨T,δ,pt,pd,fun u t ht B mb sub vol w bound off => ?_⟩
  let f := B.indicator (fun _ => (1:ℝ))
  let g := discount hK (r/2) t u
  have i : IntegrableOn f K volume := (integrableOn_const hK.compact.measure_lt_top.ne).indicator mb
  have j : IntegrableOn g K volume := (discount_continuous hK _ _ _).continuousOn.integrableOn_compact
    hK.compact
  refine ⟨fun x => 4*f x + 4*A*g x,(i.const_mul _).add (j.const_mul _),fun x hx => ?_,?_⟩
  · change discount hK r t u x * w x ^ 2 ≤ 4*f x + 4*A*g x
    have p : 0 ≤ g x := (Real.exp_pos _).le
    have q : 0 ≤ f x := indicator_nonneg (fun _ _ => zero_le_one) _
    have pw : (w x)^2 ≤ 4 := by
      have l := pow_le_pow_left₀ (abs_nonneg _) (bound x) 2
      rw [sq_abs] at l
      exact l.trans_eq (by norm_num)
    by_cases h : x ∈ B
    · have a : discount hK r t u x ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pr.le)
          (mul_nonneg ht.le (depth_nonneg hK u hx)))
      rw [show f x = 1 from indicator_of_mem h _,mul_one]
      exact ((mul_le_of_le_one_left (sq_nonneg _) a).trans pw).trans
        (le_add_of_nonneg_right (by positivity))
    by_cases b : x ∈ cap hK u (T*t⁻¹)
    · rw [off x b h,zero_pow (by decide : 2 ≠ 0),mul_zero];positivity
    have out : T*t⁻¹ < depth hK u x := lt_of_not_ge (fun d => b ⟨hx,d⟩)
    rw [← div_eq_mul_inv,div_lt_iff₀ ht,mul_comm (depth _ _ _)] at out
    have e : discount hK r t u x ≤ A*g x := by
      unfold A g discount
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left out.le pr.le])
    exact (mul_le_mul e pw (sq_nonneg _) (by positivity)).trans
      (le_trans (le_of_eq (by ring : A*g x*4 = 4*A*g x)) (le_add_of_nonneg_left (by positivity)))
  · rw [integral_add (i.const_mul _) (j.const_mul _),integral_const_mul,integral_const_mul]
    have eq : (∫ x in K, f x) = volume.real B := by
      unfold f
      rw [setIntegral_indicator mb,inter_eq_self_of_subset_right (sub.trans inter_subset_left),
        setIntegral_const,smul_eq_mul,mul_one]
    rw [eq]
    have a := vol.trans (mul_le_mul_of_nonneg_left (growth hK u t⁻¹ pt) pd.le)
    refine (add_le_add (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 4))
      (mul_le_mul_of_nonneg_left (m u t ht) (by positivity : 0 ≤ 4*A))).trans ?_
    have e : 4 * (δ * T^n) = η/2 := by unfold δ;field_simp
    have z : 4*(δ*T^n) + 4*A*L ≤ η := by linarith only [e,small]
    simp only [← mul_assoc,← add_mul]
    rw [← mul_assoc 4 δ] at z
    exact mul_le_mul_of_nonneg_right z measureReal_nonneg

/-- The uniform cap estimate in Section 4, directly in physical
coordinates. There is no restriction on the number of faces of A. -/
theorem sector_comparison {ζ : C(V,ℝ)} (der : ∀ x, HasFDerivAt ζ (innerSL ℝ (D x)) x)
    {R : ℝ} (bd : ∀ x, ‖D x‖ ≤ R) (en : F.EnergyBound) {c : V} (hc : c ∈ interior K)
    (b : Cutoff) (hb : b.rOut < 1 / 2) (Q : Patch hK) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ z ∈ Q.graph, ∀ A : Set V, sector c A →
      |∫ x in K, A.indicator (F.residual hK b t z.2) x| ≤
        ε * volume.real (cap hK z.2 t⁻¹) := by
  obtain ⟨η,pη,small⟩ := F.small_test hK en bd b hb (half_pos he)
  obtain ⟨T,δ,pT,pδ,cost⟩ := sector_cost hK (sub_pos.mpr hb) pη
  obtain ⟨d,k,pd,approx⟩ := sector_approximation (E := V) pδ
  filter_upwards [eventually_gt_atTop 0,F.finite_comparison hK der bd en hc b hb Q
    (ramp_continuous d) (ramp_bounds d) k (half_pos he)] with t ht comp
  intro z hz A ha
  have pq : 0 < T := by linarith
  let u := z.2
  obtain ⟨s,B,size,pol,m,sub,vol,eq⟩ := approx _ (cap_body hK u (by positivity :
    0 < T*t⁻¹)) c A ha
  have a : ∀ v ∈ s, Polar (cap hK u t⁻¹) c v := by
    intro v hv x hx
    exact pol v hv _ ⟨hx.1,le_trans hx.2 (le_mul_of_one_le_left (inv_pos.mpr ht).le pT)⟩
  let f := gates (ramp d) c s
  let w := fun x => A.indicator (fun _ => (1:ℝ)) x - f x
  have bw (x) : |w x| ≤ 2 := by
    have e : |A.indicator (fun _ => (1:ℝ)) x| ≤ 1 := by
      by_cases h : x ∈ A <;> simp [h]
    exact (abs_sub _ _).trans ((add_le_add e (gates_bounded (ramp_bounds d) c s x)).trans
      (by norm_num))
  obtain ⟨g,i,j,q⟩ := cost u t ht B m sub vol w bw (fun x hx d' => sub_eq_zero.mpr (eq x hx d'))
  have err := small _ (Q.unit z hz) t ht w g i j q
  have ch (x) : w x * F.residual hK b t u x = A.indicator (F.residual hK b t u) x -
      f x * F.residual hK b t u x := by
    unfold w
    by_cases h : x ∈ A <;> simp [h,sub_mul]
  have r := F.residual_integrable hK b t u
  have y : IntegrableOn (fun x => f x * F.residual hK b t u x) K volume :=
    IntegrableOn.continuousOn_mul (gates_continuous (ramp_continuous d) _ _).continuousOn
      r hK.compact
  change |∫ x in K, w x * F.residual hK b t u x| ≤ _ at err
  simp_rw [ch] at err
  rw [integral_sub (r.indicator ha.1) y] at err
  have test := comp z hz s size a
  change |∫ x in K, f x * F.residual hK b t u x| ≤ _ at test
  have ok := (abs_add_le _ _).trans (add_le_add err test)
  rw [sub_add_cancel,← add_mul,add_halves] at ok
  exact ok

def selected (b : Cutoff) (ψ : C(V,ℝ)) (t : ℝ) (r : V → V) (x : V) :=
  ψ (r x) * F.residual hK b t (r x) x

theorem joint (D : C(V,V)) (b : Cutoff) (t : ℝ) :
    Continuous (fun z : P => shifted D b t z.1 0 z.2) := by
  have cb : Continuous (fun r => b r) := b.continuous
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z : P => fun a : ℝ =>
        b a * ⟪D (t • (a • z.1) + 0),z.1⟫ * (a * Real.exp (-a*z.2)))
      (by unfold Function.uncurry;fun_prop) 0 1

theorem residual_meas (b : Cutoff) (t : ℝ) (u : V) :
    Measurable (F.residual hK b t u) := by
  have c : Measurable (F.component u) := Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.mul (Lp.stronglyMeasurable (F.X i)).measurable
  have d : Continuous (fun x => t * depth hK u x) := by unfold depth;fun_prop
  exact (c.mul (((depth_regular b).1.comp d).measurable)).sub
    (((shifted_continuous D b t u 0).comp d).measurable)

/-- The selected plane is competitive on each ray. No measurability
in the frequency parameter is needed. -/
def Approximation (c : V) (Q : Patch hK) (A t : ℝ) (r : V → V) : Prop :=
  Measurable r ∧ (∀ x, ‖r x‖ = 1) ∧ ∀ z ∈ Q.graph,
    ∀ a : ℝ, 0 < a → let u := r ((1-a) • c + a • z.1)
    ∃ v : V, ‖v‖ = 1 ∧ depth hK v z.1 ≤ 4 * 2 ^ Module.finrank ℝ V * (t⁻¹/A) ∧
      depth hK u z.1 / depth hK u c ≤ depth hK v z.1 / depth hK v c

theorem choose_planes {ζ : C(V,ℝ)} (der : ∀ x, HasFDerivAt ζ (innerSL ℝ (D x)) x)
    {R : ℝ} (bd : ∀ x, ‖D x‖ ≤ R) (en : F.EnergyBound) {c : V} (hc : c ∈ interior K)
    (b : Cutoff) (hb : b.rOut < 1 / 2) (ψ : C(V,ℝ)) (Q : Patch hK)
    (ne : Q.graph.Nonempty) {A : ℝ} (pa : 1 ≤ A) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∃ r : V → V, Approximation hK c Q A t r ∧
      Measurable (F.selected hK b ψ t r) ∧ |∫ x in K, F.selected hK b ψ t r x| ≤ ε*t⁻¹ := by
  classical
  obtain ⟨m,_,pm,_,_,d⟩ := centre_bounds hK hc
  obtain ⟨M,hm⟩ := (isCompact_sphere (0:V) 1).exists_bound_of_continuousOn ψ.continuous.continuousOn
  let H := |M|+1
  have pH : 0 < H := by unfold H;positivity
  obtain ⟨L,hL,pack⟩ := Q.packed ne hc pa
  let δ := ε/(H*L)
  have pd : 0 < δ := by unfold δ;positivity
  filter_upwards [eventually_gt_atTop 0,F.sector_comparison hK der bd en hc b hb Q pd] with t ht e
  obtain ⟨s,r,mr,mem,src,cells,mini,cov,vol⟩ := pack t ht
  have unit (v) (hv : v ∈ s) : ‖v‖ = 1 := by
    obtain ⟨z,hz,rfl⟩ := src v hv
    exact Q.unit z hz
  have low (v) (hv : v ∈ s) : 0 < depth hK v c := pm.trans_le (d v (unit v hv)).1
  refine ⟨r,⟨mr,fun x => unit _ (mem x),fun z hz a ha => ?_⟩,?_⟩
  · obtain ⟨v,hv,bv⟩ := cov z hz
    exact ⟨v,unit v hv,bv,(cell_ray hK (U := (s : Set V)) (mem _) low ha z.1).mp
      (mini _) v hv⟩
  let B := fun v => {x | r x = v}
  let f := fun v => (B v).indicator (F.residual hK b t v)
  have i (v) (hv : v ∈ s) : IntegrableOn (f v) K volume :=
    (F.residual_integrable hK b t v).indicator (cells v hv).1
  have j (v) (hv : v ∈ s) : |ψ v * ∫ x in K, f v x| ≤
      H * δ * volume.real (cap hK v t⁻¹) := by
    have h : |ψ v| ≤ H := (hm _ (mem_sphere_zero_iff_norm.mpr (unit v hv))).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    obtain ⟨z,hz,rfl⟩ := src _ hv
    rw [abs_mul,mul_assoc]
    exact mul_le_mul h (e z hz _ (cells _ hv)) (abs_nonneg _) pH.le
  have eq (x) : F.selected hK b ψ t r x = ∑ v ∈ s, ψ v * f v x := by
    rw [Finset.sum_eq_single_of_mem (r x) (mem x)]
    · rw [show f (r x) x = F.residual hK b t (r x) x from
        indicator_of_mem (show x ∈ B (r x) from rfl) _]
      rfl
    intro v _ hv
    rw [show f v x = 0 from indicator_of_notMem (show x ∉ B v from fun h => hv h.symm) _,mul_zero]
  constructor
  · rw [funext eq]
    exact Finset.measurable_fun_sum _ fun v _ => measurable_const.mul
      ((F.residual_meas hK b t v).indicator (mr (measurableSet_singleton v)))
  simp_rw [eq]
  rw [integral_finsetSum _ (fun v hv => (i v hv).const_mul (ψ v))]
  simp_rw [integral_const_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum j).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left vol (mul_pos pH pd).le).trans_eq ?_
  unfold δ
  field_simp

end PhysicalField

end Matheron.Surface
