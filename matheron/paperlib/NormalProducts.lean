import NormalShift
import PhysicalCaps
import LaplaceApproximation

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal Pointwise
noncomputable section
namespace Matheron.Surface
open Tails
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
local notation "P" => V × ℝ
variable {K : Set (EuclideanSpace ℝ (Fin n))}

open Caps
variable {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {D : C(EuclideanSpace ℝ (Fin n),EuclideanSpace ℝ (Fin n))}
namespace PhysicalField
variable (F : PhysicalField K p D) (hK : Body K)

theorem component_sq (u : V) (hu : ‖u‖ = 1) (x : V) :
    (F.component u x)^2 ≤ ∑ i, F.X i x ^ 2 := by
  have unit : ∑ i, u i ^ 2 = 1 := by
    simpa only [Real.norm_eq_abs, sq_abs, hu, one_pow] using (EuclideanSpace.norm_sq_eq u).symm
  simpa only [component, unit, one_mul] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => u i) (fun i => F.X i x)

private theorem depth_decay (b : Cutoff)
    {g : ℝ → ℝ} {R : ℝ} (bnd : ∀ r, |g r| ≤ R)
    {s : ℝ} (hs : 0 ≤ s) :
    |depthKernel (fun r => b r * g r) s| ≤ Real.exp (-(1/2-b.rOut)*s) * R := by
  let M := Real.exp (-(1/2-b.rOut)*s) * R
  have pm : 0 ≤ M := mul_nonneg (Real.exp_pos _).le ((abs_nonneg _).trans (bnd 0))
  rw [depthKernel,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ _ in (0:ℝ)..1, M := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _ intervalIntegrable_const
      filter_upwards with r hr
      by_cases h : r < 1/2-b.rOut
      · have z := b.zero_of_le_dist (x := r) (by
          rw [Real.dist_eq]
          exact le_trans (by linarith) (neg_le_abs _))
        simpa [z] using pm
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_nonneg b.nonneg,
        abs_of_pos hr.1,abs_of_pos (Real.exp_pos _)]
      refine le_trans (mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) b.le_one)
        (mul_le_of_le_one_left (Real.exp_pos _).le hr.2) (mul_nonneg hr.1.le (Real.exp_pos _).le) (abs_nonneg _)) ?_
      unfold M
      rw [mul_comm _ R]
      exact mul_le_mul (bnd _) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith) hs)) (Real.exp_pos _).le
          ((abs_nonneg _).trans (bnd r))
    _ = _ := by rw [intervalIntegral.integral_const,sub_zero,one_smul]

theorem residual_bound {R : ℝ} (bd : ∀ x, ‖D x‖ ≤ R) (b : Cutoff)
    {u : V} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) {x : V} (hx : x ∈ K) :
    |F.residual hK b t u x| ≤ Real.exp (-(1/2-b.rOut)*(t * depth hK u x)) *
      (|F.component u x|+R) := by
  have sn := mul_nonneg ht.le (depth_nonneg hK u hx)
  have q := depth_decay b (g := fun _ => 1)
    (R := 1) (fun _ => by norm_num) sn
  simp only [mul_one] at q
  let g := fun r : ℝ => ⟪D (t • (r • u) + 0),u⟫
  have a (r) : |g r| ≤ R := by
    exact (abs_real_inner_le_norm (D (t • (r • u) + 0)) u).trans (by rw [hu,mul_one]; exact bd _)
  rw [residual,mul_add]
  refine (abs_sub _ _).trans (add_le_add ?_ (depth_decay b a sn))
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right q (abs_nonneg _)

def power (R : ℝ) (x : V) := 2 * (R^2 + ∑ i, F.X i x ^ 2)

theorem power_pos (R : ℝ) (x : V) : 0 ≤ F.power R x := by unfold power; positivity

theorem power_bound (R : ℝ) (u : V) (hu : ‖u‖ = 1) (x : V) :
    (|F.component u x|+R)^2 ≤ F.power R x := by
  unfold power
  linarith only [sq_nonneg (|F.component u x|-R),sq_abs (F.component u x),F.component_sq u hu x]

end PhysicalField

namespace PhysicalField
variable (F : PhysicalField K p D) (hK : Body K)

def discount (a t : ℝ) (u x : V) := Real.exp (-a * (t * depth hK u x))

theorem discount_continuous (a t : ℝ) (u : V) : Continuous (discount hK a t u) := by
  unfold discount depth
  fun_prop

theorem power_estimate (en : F.EnergyBound) (R : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : V, ∀ t : ℝ, 0 < t →
      IntegrableOn (fun x => discount hK a t u x * F.power R x) K volume ∧
      (∫ x in K, discount hK a t u x * F.power R x) ≤ C * volume.real (cap hK u t⁻¹) := by
  obtain ⟨B,hB,e⟩ := en
  obtain ⟨L,hL,m⟩ := exponential_mass hK ha
  refine ⟨2 * (R^2+B+1)*L,by positivity,fun u t ht => ?_⟩
  let v := (a*t) • u
  let d := Real.exp (-(a*t) * hK.support 0 u)
  have pd : 0 < d := Real.exp_pos _
  let Y := fun x => ∑ i, F.X i x ^ 2
  have iy : IntegrableOn (fun x => Tilt v x * Y x) K volume := by
    simp_rw [Y,Finset.mul_sum]
    exact integrable_finsetSum _ (fun j _ => Weighted.tilt_sq hK (Lp.memLp _) v)
  have it : IntegrableOn (Tilt v) K volume :=
    Integrable.of_integral_ne_zero (hK.laplace_pos v).ne'
  have eq (x) : discount hK a t u x = d * Tilt v x := by
    unfold discount d Tilt v depth
    rw [real_inner_smul_left,← Real.exp_add]
    congr 1;ring
  have eq' (x) : discount hK a t u x * F.power R x =
      2 * d * (R^2 * Tilt v x + Tilt v x * Y x) := by
    rw [eq,power]
    unfold Y
    ring
  simp_rw [eq']
  refine ⟨(((it.const_mul _).add iy).const_mul _),?_⟩
  rw [integral_const_mul,integral_add (it.const_mul _) iy,integral_const_mul]
  have z : 0 < (∫ x in K, Tilt v x) := hK.laplace_pos v
  have ez : (∫ x in K, Tilt v x * Y x) ≤ B * (∫ x in K, Tilt v x) := e v
  have q : d * (∫ x in K, Tilt v x) ≤ L * volume.real (cap hK u t⁻¹) := by
    rw [← integral_const_mul]
    simp_rw [← eq]
    exact m u t ht
  calc
    _ ≤ 2*d*((R^2+B+1) * (∫ x in K, Tilt v x)) :=
      mul_le_mul_of_nonneg_left (by linarith only [ez,z]) (by positivity)
    _ = 2*(R^2+B+1)*(d * ∫ x in K, Tilt v x) := by ring
    _ ≤ _ := by rw [mul_assoc (2*_) L];exact mul_le_mul_of_nonneg_left q (by positivity)

/-- A single tolerance works at every scale. The error of a test is
measured with a decaying weight on the original body. -/
theorem small_test (en : F.EnergyBound) {R : ℝ} (bd : ∀ x, ‖D x‖ ≤ R) (b : Cutoff)
    (hb : b.rOut < 1 / 2) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ u : V, ‖u‖ = 1 → ∀ t : ℝ, 0 < t →
      ∀ w : V → ℝ, ∀ g : V → ℝ, IntegrableOn g K volume →
      (∀ x ∈ K, discount hK (1/2-b.rOut) t u x * (w x)^2 ≤ g x) →
      (∫ x in K, g x) ≤ η * volume.real (cap hK u t⁻¹) →
      |∫ x in K, w x * F.residual hK b t u x| ≤ ε * volume.real (cap hK u t⁻¹) := by
  obtain ⟨C,hC,est⟩ := F.power_estimate hK en R (sub_pos.mpr hb)
  let d := ε / (2*C)
  have pd : 0 < d := by unfold d; positivity
  refine ⟨d*(ε/2),by positivity,fun u hu t ht w g ig mg vol => ?_⟩
  obtain ⟨ip,pow⟩ := est u t ht
  let k := discount hK (1/2-b.rOut) t u
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x in K, d * (k x * F.power R x) + d⁻¹ * g x := by
      refine norm_integral_le_of_norm_le ((ip.const_mul _).add (ig.const_mul _)) ?_
      filter_upwards [ae_restrict_mem hK.compact.measurableSet] with x hx
      rw [Real.norm_eq_abs,abs_mul]
      refine (mul_le_mul_of_nonneg_left (F.residual_bound hK bd b hu ht hx)
        (abs_nonneg _)).trans ?_
      let y := |F.component u x| + R
      have py : y^2 ≤ F.power R x := F.power_bound R u hu x
      have pk : 0 ≤ k x := (Real.exp_pos _).le
      have o : |w x| * y ≤ d * F.power R x + d⁻¹ * (w x)^2 := by
        apply le_of_mul_le_mul_left _ pd
        rw [mul_add d (d * _) _,mul_inv_cancel_left₀ pd.ne']
        linarith only [sq_nonneg (d*y - |w x|),sq_abs (w x),
          sq_nonneg (d*y),sq_nonneg (w x),mul_le_mul_of_nonneg_left py (sq_nonneg d)]
      refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mg x hx)
        (inv_pos.mpr pd).le))
      change |w x| * (k x * y) ≤ d * (k x * F.power R x) + d⁻¹ * (k x * _)
      linarith only [mul_le_mul_of_nonneg_left o pk]
    _ ≤ _ := by
      rw [integral_add (ip.const_mul _) (ig.const_mul _),integral_const_mul,integral_const_mul]
      refine (add_le_add (mul_le_mul_of_nonneg_left pow pd.le)
        (mul_le_mul_of_nonneg_left vol (inv_pos.mpr pd).le)).trans_eq ?_
      unfold d
      field_simp
      ring

end PhysicalField

namespace PhysicalField
variable (F : PhysicalField K p D) (hK : Body K)

open LaplaceTests

def gates (g : ℝ → ℝ) (c : V) (s : Finset V) (x : V) :=
  ∏ v ∈ s, g (contrast c v x)

theorem gates_continuous {g : ℝ → ℝ} (hg : Continuous g) (c : V) (s : Finset V) :
    Continuous (gates g c s) := by
  unfold gates contrast
  fun_prop

theorem gates_bounded {g : ℝ → ℝ} (bg : ∀ x, |g x| ≤ 1) (c : V) (s : Finset V) (x : V) :
    |gates g c s x| ≤ 1 := by
  rw [gates, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => bg _)

def trial (b : Cutoff) (c : V) (g : ℝ → ℝ) (t : ℝ) (u : V) (s : Finset V)
    (a : ℝ) (ξ : V) (x : V) :=
  Real.exp (a * contrast c ξ x) * gates g c s x * F.residual hK b t u x

theorem trial_integrable (b : Cutoff) (c : V) {g : ℝ → ℝ} (hg : Continuous g)
    (t : ℝ) (u : V) (s : Finset V) (a : ℝ) (ξ : V) :
    IntegrableOn (F.trial hK b c g t u s a ξ) K volume := by
  have cg := gates_continuous hg c s
  exact IntegrableOn.continuousOn_mul (g := fun x => Real.exp (a * contrast c ξ x) * gates g c s x)
    (by unfold contrast;fun_prop) (F.residual_integrable hK b t u) hK.compact

/-- After any bounded number of gates, reserve a neighbourhood of
zero for one more exponential test. -/
def Tests (b : Cutoff) (c : V) (Q : Patch hK) (g : ℝ → ℝ) (k : ℕ) (d : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ z ∈ Q.graph,
    ∀ s : Finset V, s.card ≤ k → (∀ v ∈ s, Polar (cap hK z.2 t⁻¹) c v) →
    ∀ ξ : V, Polar (cap hK z.2 t⁻¹) c ξ →
    |∫ x in K, F.trial hK b c g t z.2 s d ξ x| ≤ ε * volume.real (cap hK z.2 t⁻¹)

variable {F hK} {b : Cutoff} {Q : Patch hK} {c : EuclideanSpace ℝ (Fin n)}
    {g : ℝ → ℝ} {k : ℕ} {a d : ℝ}

theorem Tests.sums (h : F.Tests hK b c Q g k d) (hg : Continuous g)
    (ha : 0 < a) (ad : 2*a ≤ d) {f : ℝ → ℝ} (hf : f ∈ LaplaceTests.sums a) :
    Continuous f ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ z ∈ Q.graph,
      ∀ s : Finset V, s.card ≤ k → (∀ v ∈ s, Polar (cap hK z.2 t⁻¹) c v) →
      ∀ ξ v : V, Polar (cap hK z.2 t⁻¹) c ξ → Polar (cap hK z.2 t⁻¹) c v →
      |∫ x in K, f (contrast c v x) * F.trial hK b c g t z.2 s a ξ x| ≤
        ε * volume.real (cap hK z.2 t⁻¹) := by
  have pd : 0 < d := by linarith
  unfold LaplaceTests.sums at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨r,hr,rfl⟩ := hf
    refine ⟨by fun_prop,fun ε he => ?_⟩
    filter_upwards [h ε he] with t ht
    intro z hz s hs ps ξ v px pv
    let y := d⁻¹ • (a • ξ + r • v)
    have pol : Polar (cap hK z.2 t⁻¹) c y := by
      intro x hx
      unfold y contrast
      rw [real_inner_smul_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
        abs_mul,abs_of_pos (inv_pos.mpr pd),inv_mul_le_iff₀ pd,mul_one]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos ha]
      exact (add_le_add (mul_le_of_le_one_right ha.le (px x hx))
        (mul_le_of_le_one_right (abs_nonneg _) (pv x hx))).trans (by linarith)
    refine le_trans (le_of_eq (congrArg abs (integral_congr_ae ?_))) (ht z hz s hs ps y pol)
    filter_upwards with x
    unfold trial y contrast
    rw [real_inner_smul_left _ _ d⁻¹,mul_inv_cancel_left₀ pd.ne',inner_add_left,
      real_inner_smul_left,real_inner_smul_left,Real.exp_add]
    ring
  | zero =>
    exact ⟨continuous_const,fun ε he => .of_forall fun _ _ _ _ _ _ _ _ _ _ => by
      simp only [Pi.zero_apply,zero_mul,integral_zero,abs_zero]
      exact mul_nonneg he.le measureReal_nonneg⟩
  | add f l _ _ ih jh =>
    refine ⟨ih.1.add jh.1,fun ε he => ?_⟩
    filter_upwards [ih.2 _ (half_pos he),jh.2 _ (half_pos he)] with t h₁ h₂
    intro z hz s hs ps ξ v px pv
    have i := F.trial_integrable hK b c hg t z.2 s a ξ
    have j {q : ℝ → ℝ} (cq : Continuous q) : IntegrableOn
        (fun x => q (contrast c v x) * F.trial hK b c g t z.2 s a ξ x) K volume :=
      IntegrableOn.continuousOn_mul (by unfold contrast;fun_prop) i hK.compact
    simp_rw [Pi.add_apply,add_mul]
    rw [integral_add (j ih.1) (j jh.1)]
    exact (abs_add_le _ _).trans ((add_le_add (h₁ z hz s hs ps ξ v px pv)
      (h₂ z hz s hs ps ξ v px pv)).trans_eq (by rw [← add_mul,add_halves]))
  | smul r f _ ih =>
    refine ⟨continuous_const.smul ih.1,fun ε he => ?_⟩
    have p : 0 < |r|+1 := by positivity
    filter_upwards [ih.2 _ (div_pos he p)] with t ht
    intro z hz s hs ps ξ v px pv
    simp_rw [Pi.smul_apply,smul_eq_mul,mul_assoc r]
    rw [integral_const_mul,abs_mul]
    refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) (ht z hz s hs ps ξ v px pv)
      (abs_nonneg _) p.le).trans_eq ?_
    rw [← mul_assoc,mul_div_cancel₀ _ p.ne']

end PhysicalField

namespace PhysicalField
open LaplaceTests
private theorem approximation_cost {a r s X Y G U e : ℝ} (pa : 0 < a) (hs : 0 ≤ s)
    (lo : 12*a ≤ r/2) (pe : 0 < e) (mx : |X| ≤ 1 + 2*s) (my : |Y| ≤ 1 + 2*s)
    (mg : |G| ≤ e * Real.exp (2*a*|Y|)) (mu : |U| ≤ 1) :
    Real.exp (-r*s) * (G * (Real.exp (a*X) * U))^2 ≤
      e^2 * Real.exp (6*a) * Real.exp (-(r/2)*s) := by
  have b : |G * (Real.exp (a*X) * U)| ≤ e * Real.exp (3*a*(1+2*s)) := by
    rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul mg (mul_le_of_le_one_right (Real.exp_pos _).le mu)
      (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (by positivity)).trans ?_
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ pe.le
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left ((le_abs_self _).trans mx) pa.le,
      mul_le_mul_of_nonneg_left my pa.le]
  have z := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs,mul_pow e, sq (Real.exp _),← Real.exp_add] at z
  refine (mul_le_mul_of_nonneg_left z (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,mul_assoc (e^2),← Real.exp_add,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_right lo hs])) (sq_nonneg _)

variable {F : PhysicalField K p D} {hK : Body K} {b : Cutoff} {Q : Patch hK}
    {c : EuclideanSpace ℝ (Fin n)} {g : ℝ → ℝ} {k : ℕ} {a d R : ℝ}

/-- Adjoin a continuous gate. The number of factors is fixed first.
The permissible slope then shrinks, independently of the selected cap. -/
theorem Tests.step (h : F.Tests hK b c Q g k d) (pd : 0 < d)
    (en : F.EnergyBound) (bd : ∀ x, ‖D x‖ ≤ R) (hb : b.rOut < 1 / 2)
    (hg : Continuous g) (bg : ∀ x, |g x| ≤ 1) :
    ∃ a : ℝ, 0 < a ∧ F.Tests hK b c Q g (k+1) a := by
  classical
  let r := 1/2-b.rOut
  have pr : 0 < r := sub_pos.mpr hb
  let a := min (d/2) (r/24)
  have pa : 0 < a := by unfold a; positivity
  have ad : 2*a ≤ d := by linarith only [show a ≤ d/2 from min_le_left _ _]
  have lo : 12*a ≤ r/2 := by linarith only [show a ≤ r/24 from min_le_right _ _]
  refine ⟨a,pa,fun ε he => ?_⟩
  obtain ⟨η,pη,small⟩ := F.small_test hK en bd b hb (half_pos he)
  obtain ⟨L,hL,m⟩ := exponential_mass hK (half_pos pr)
  let e := Real.sqrt (η / (Real.exp (6*a)*L))
  have pe : 0 < e := by unfold e; positivity
  obtain ⟨f,hf,app⟩ := density pa hg bg pe
  obtain ⟨cf,comp⟩ := h.sums hg pa ad hf
  filter_upwards [eventually_gt_atTop 0,comp _ (half_pos he),h ε he] with t ht good old
  intro z hz s hs ps ξ px
  let u := z.2
  have hu : ‖u‖ = 1 := Q.unit z hz
  have sub : ∀ x, Polar (cap hK u t⁻¹) c x → Polar (cap hK u t⁻¹) c ((a/d) • x) := by
    intro x hx y hy
    rw [contrast,real_inner_smul_left,abs_mul,abs_of_pos (div_pos pa pd)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pd).mpr (by linarith))).trans (hx y hy)
  by_cases sk : s.card ≤ k
  · have o := old z hz s sk ps _ (sub _ px)
    simpa only [trial,contrast,real_inner_smul_left,← mul_assoc d (a/d),
      mul_div_cancel₀ _ pd.ne'] using o
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  let l := s.erase v
  have sl : l.card ≤ k := by unfold l; rw [Finset.card_erase_of_mem hv];omega
  have pl (y) (hy : y ∈ l) := ps y (Finset.mem_of_mem_erase hy)
  let w := fun x => (g (contrast c v x) - f (contrast c v x)) *
    (Real.exp (a * contrast c ξ x) * gates g c l x)
  let H := fun x => e^2 * Real.exp (6*a) * discount hK (r/2) t u x
  have i : IntegrableOn H K volume :=
    ((discount_continuous hK _ _ _).continuousOn.integrableOn_compact hK.compact).const_mul _
  have j (x) (hx : x ∈ K) : discount hK r t u x * w x ^ 2 ≤ H x :=
    approximation_cost pa (mul_nonneg ht.le (depth_nonneg hK u hx)) lo pe
      (px.growth ht hx) ((ps v hv).growth ht hx) (app _) (gates_bounded bg _ _ _)
  have j' : (∫ x in K, H x) ≤ η * volume.real (cap hK u t⁻¹) := by
    unfold H
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (m u t ht) (by positivity)).trans_eq ?_
    rw [← mul_assoc, mul_assoc (e^2),show e^2 = η / (Real.exp (6*a)*L) from
      Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have err := small u hu t ht w H i j j'
  have sum := good z hz l sl pl ξ v px (ps v hv)
  let Y := fun x => f (contrast c v x) * F.trial hK b c g t u l a ξ x
  have yi : IntegrableOn Y K volume :=
    IntegrableOn.continuousOn_mul (g := fun x => f (contrast c v x))
      (by unfold contrast;fun_prop) (F.trial_integrable hK b c hg t u l a ξ) hK.compact
  have eq (x) : w x * F.residual hK b t u x = F.trial hK b c g t u s a ξ x - Y x := by
    have prod : gates g c s x = g (contrast c v x) * gates g c l x :=
      (Finset.mul_prod_erase s (fun j => g (contrast c j x)) hv).symm
    unfold Y trial w
    rw [prod]
    ring
  simp_rw [eq] at err
  rw [integral_sub (F.trial_integrable hK b c hg t u s a ξ) yi] at err
  have e' := (abs_add_le _ _).trans (add_le_add err sum)
  change |(_ - ∫ x in K, Y x) + (∫ x in K, Y x)| ≤ _ at e'
  rwa [sub_add_cancel,← add_mul,add_halves] at e'

end PhysicalField

namespace PhysicalField
/-- Uniform vanishing against products of at most k continuous gates.
The affine tests themselves may vary with the body cap and scale. -/
theorem finite_comparison (F : PhysicalField K p D) (hK : Body K) {ζ : C(V,ℝ)}
    (der : ∀ x, HasFDerivAt ζ (innerSL ℝ (D x)) x)
    {R : ℝ} (bd : ∀ x, ‖D x‖ ≤ R) (en : F.EnergyBound) {c : V} (hc : c ∈ interior K)
    (b : Cutoff) (hb : b.rOut < 1 / 2) (Q : Patch hK)
    {g : ℝ → ℝ} (hg : Continuous g) (bg : ∀ x, |g x| ≤ 1) (k : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ z ∈ Q.graph,
      ∀ s : Finset V, s.card ≤ k → (∀ v ∈ s, Polar (cap hK z.2 t⁻¹) c v) →
        |∫ x in K, gates g c s x * F.residual hK b t z.2 x| ≤
          ε * volume.real (cap hK z.2 t⁻¹) := by
  have tr : ∃ a : ℝ, 0 < a ∧ F.Tests hK b c Q g k a := by
    induction k with
    | zero =>
      obtain ⟨d,pd,exp⟩ := F.exponential_comparison hK der bd hc b hb
      refine ⟨d,pd,fun ε he => ?_⟩
      filter_upwards [exp Q ε he] with t ht
      intro z hz s hs _ ξ hξ
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)]
      simpa only [trial,gates,Finset.prod_empty,mul_one] using ht z hz ξ hξ
    | succ k ih =>
      obtain ⟨d,pd,ih⟩ := ih
      exact ih.step pd en bd hb hg bg
  obtain ⟨d,_,ok⟩ := tr
  filter_upwards [ok ε he] with t ht
  intro z hz s hs ps
  have e := ht z hz s hs ps 0 (fun x _ => by simp [contrast])
  simpa only [trial,contrast,inner_zero_left,mul_zero,Real.exp_zero,one_mul] using e

end PhysicalField

end Matheron.Surface
