import ConeComparison
import ConePatch
import DepthSlab

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal Pointwise
noncomputable section
namespace Matheron.Surface
open Tails
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
variable {K : Set (EuclideanSpace ℝ (Fin n))}

variable {hK : Body K}
namespace BoundaryFrame
variable (B : BoundaryFrame hK)

open Caps PhysicalField Convex TauCeti

theorem centre_interior : B.centre ∈ interior K := by
  have h := B.zero
  rw [ConvexBody.coe_vadd,interior_vadd] at h
  obtain ⟨x,hx,e⟩ := h
  change -B.centre+x = 0 at e
  rw [neg_add_eq_zero.mp e]
  exact hx

def fraction (t : ℝ) (z : S × ℝ) := 1-t⁻¹*z.2/B.height z.1

theorem height_pos (a : S) : 0 < B.height a :=
  mul_pos (B.radius_pos _) (B.cosine_pos _)

theorem ray_form (t : ℝ) (z : S × ℝ) :
    B.depthPoint t⁻¹ z =
      (1-B.fraction t z) • B.centre + B.fraction t z • B.point z.1 := by
  have hr := B.radius_pos z.1
  have hc := B.cosine_pos z.1
  have eq : B.height z.1 • B.ray z.1 = B.point z.1 - B.centre := by
    rw [B.chart,add_sub_cancel_left,height,ray,smul_smul,mul_inv_cancel_right₀ hc.ne']
    rfl
  have k : (t⁻¹*z.2/B.height z.1) • (B.point z.1 - B.centre) = t⁻¹ • (z.2 • B.ray z.1) := by
    rw [← eq,smul_smul,div_mul_cancel₀ _ (B.height_pos _).ne',smul_smul]
  rw [depthPoint,← k,smul_sub,fraction,sub_sub_cancel,sub_smul,one_smul]
  abel

theorem height_support : ∀ᵐ a ∂B.law, B.height a = depth hK (B.dir a) B.centre := by
  filter_upwards [B.ray_normal,B.contact] with a dot eq
  have c := B.cosine_pos a
  change ⟪B.point a,B.dir a⟫ = hK.support 0 (B.dir a) at eq
  have e : B.height a • B.ray a = B.point a - B.centre := by
    rw [B.chart,add_sub_cancel_left,height,ray,smul_smul,mul_inv_cancel_right₀ c.ne']
    rfl
  have b := congrArg (fun x => ⟪B.dir a,x⟫) e
  simp only [real_inner_smul_right,dot,mul_one,inner_sub_right] at b
  rw [depth,← eq,real_inner_comm (B.dir a)]
  exact b

theorem active_fraction {t : ℝ} {z : S × ℝ} (h : B.weight t⁻¹ z ≠ 0) :
    0 < B.fraction t z := by
  have b : t⁻¹*z.2 < B.height z.1 := by
    by_contra ng
    exact h (by simp [weight,jacobi,ng])
  exact sub_pos.mpr ((div_lt_one (B.height_pos _)).mpr b)

theorem exact_depth {t : ℝ} (ht : 0 < t) (u : V) (z : S × ℝ) :
    t * depth hK u (B.depthPoint t⁻¹ z) =
      z.2 * depth hK u B.centre / B.height z.1 +
        B.fraction t z * (t * depth hK u (B.point z.1)) := by
  rw [B.ray_form,depth_affine _ _ _ _ _ _ (sub_add_cancel _ _),mul_add]
  congr 1
  · rw [fraction,sub_sub_cancel]
    have := B.height_pos z.1
    field_simp
  · ring

theorem depth_lower :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ᵐ z ∂B.depths, ∀ t : ℝ, 0 < t →
      B.weight t⁻¹ z ≠ 0 → ∀ u : V, ‖u‖ = 1 →
        γ*z.2 ≤ t * depth hK u (B.depthPoint t⁻¹ z) := by
  obtain ⟨m,R,pm,pR,_,d⟩ := centre_bounds hK B.centre_interior
  let γ := min 1 (m/R)
  refine ⟨γ,by unfold γ;positivity,min_le_left _ _,?_⟩
  have s : ∀ᵐ z ∂B.depths, 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  have f : ∀ᵐ z ∂B.depths, B.height z.1 = depth hK (B.dir z.1) B.centre :=
    Measure.quasiMeasurePreserving_fst.ae B.height_support
  filter_upwards [s,f] with z hz e
  intro t ht hw u hu
  rw [B.exact_depth ht]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (B.active_fraction hw).le
    (mul_nonneg ht.le (depth_nonneg hK _ (B.inside _))))
  rw [mul_comm γ, mul_div_assoc]
  have low := d u hu
  exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
    ((div_le_div_of_nonneg_left pm.le (B.height_pos _)
      (e.le.trans (d _ (B.dir_unit _)).2)).trans
        (div_le_div_of_nonneg_right low.1 (B.height_pos _).le))) hz.le

theorem exhausted (hn : 1 ≤ n) :
    ∃ Q : ℕ → Patch hK, (∀ j, (Q j).graph.Nonempty) ∧
      ∀ᵐ a ∂B.law, ∀ᶠ j in atTop, (B.point a,B.dir a) ∈ (Q j).graph := by
  have pos : B.law univ ≠ 0 := by
    intro h
    have e := B.depth_integral hn zero_lt_one (measurable_const (a := (1:ℝ)))
    have z : B.law = 0 := Measure.measure_univ_eq_zero.mp h
    have p : 0 < volume.real K := ENNReal.toReal_pos (positive hK) hK.compact.measure_lt_top.ne
    simp [depths,z] at e
    exact p.ne' e
  let d := fun j : ℕ => min (B.law univ) ((2:ℝ≥0∞)⁻¹^j)
  have pd (j) : d j ≠ 0 := (lt_min (pos_iff_ne_zero.mpr pos)
    (pos_iff_ne_zero.mpr (pow_ne_zero j (by norm_num : (2:ℝ≥0∞)⁻¹ ≠ 0)))).ne'
  choose Q small using fun j => B.regular_patch (pd j)
  let bad := fun j => {a | (B.point a,B.dir a) ∉ (Q j).graph}
  have sum : ∑' j, B.law (bad j) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' j : ℕ, (2:ℝ≥0∞)⁻¹^j)
      (by rw [ENNReal.tsum_geometric_two];norm_num) (tsum_le_tsum ?_)
    exact fun j => (small j).le.trans (min_le_right _ _)
  refine ⟨Q,fun j => ?_,?_⟩
  · by_contra ng
    have eq : bad j = univ := by ext a;simp [bad,not_nonempty_iff_eq_empty.mp ng]
    have l : B.law (bad j) < B.law univ := (small j).trans_le (min_le_left _ _)
    exact l.ne (congrArg B.law eq)
  filter_upwards [ae_eventually_notMem sum] with a ha
  exact ha.mono fun _ e => not_not.mp e

def picked (r : V → V) (t : ℝ) (z : S × ℝ) := r (B.depthPoint t⁻¹ z)
def offset (r : V → V) (t : ℝ) (z : S × ℝ) :=
  t * depth hK (B.picked r t z) (B.depthPoint t⁻¹ z)

/-- The selected normals converge at every point eventually covered.
Regularity of a single contact pair suffices for this step. -/
theorem plane_limit {Q : ℕ → Patch hK} {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (pos : ∀ j, 0 < t j) {r : ℕ → V → V}
    (app : ∀ j, Approximation hK B.centre (Q j) (j+1) (t j) (r j))
    (z : S × ℝ) (cover : ∀ᶠ j in atTop, (B.point z.1,B.dir z.1) ∈ (Q j).graph)
    (e : B.height z.1 = depth hK (B.dir z.1) B.centre) :
    Tendsto (fun j => B.picked (r j) (t j) z) atTop (𝓝 (B.dir z.1)) ∧
    Tendsto (fun j => B.offset (r j) (t j) z) atTop (𝓝 z.2) := by
  obtain ⟨m,R,pm,pR,_,d⟩ := centre_bounds hK B.centre_interior
  let u := fun j => B.picked (r j) (t j) z
  let f := fun j => depth hK (u j) (B.point z.1)
  have z0 := tendsto_inv_atTop_zero.comp ht
  have lim : Tendsto (fun j => B.fraction (t j) z) atTop (𝓝 1) := by
    simpa [fraction,Function.comp_def] using
      (tendsto_const_nhds (x := (1:ℝ))).sub ((z0.mul_const z.2).div_const (B.height z.1))
  let C := 4 * (2:ℝ)^Module.finrank ℝ V
  have cp : 0 < C := by unfold C;positivity
  have pf (j) : 0 ≤ f j := depth_nonneg hK _ (B.inside _)
  have bd : ∀ᶠ j in atTop, t j * f j ≤ (C*R/m) * (1/((j:ℝ)+1)) := by
    filter_upwards [cover,lim.eventually (lt_mem_nhds zero_lt_one)] with j hj hl
    have h := (app j).2.2 _ hj _ hl
    rw [← B.ray_form] at h
    obtain ⟨v,hv,bv,le⟩ := h
    have du : m ≤ depth hK (u j) B.centre ∧ depth hK (u j) B.centre ≤ R :=
      d _ ((app j).2.1 _)
    have dv := d _ hv
    have p := pos j
    have g : f j / depth hK (u j) B.centre ≤ C*((t j)⁻¹/(j+1)) / m :=
      le.trans ((div_le_div_of_nonneg_right bv (pm.trans_le dv.1).le).trans
        (div_le_div_of_nonneg_left (by positivity) pm dv.1))
    have h1 := (div_le_iff₀ (pm.trans_le du.1)).mp g
    have h2 := h1.trans (mul_le_mul_of_nonneg_left du.2 (by positivity))
    refine (mul_le_mul_of_nonneg_left h2 p.le).trans_eq ?_
    field_simp
  have tf : Tendsto (fun j => t j * f j) atTop (𝓝 0) := by
    have l := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C*R/m)
    rw [mul_zero] at l
    exact squeeze_zero' (.of_forall fun j => mul_nonneg (pos j).le (pf j)) bd l
  have lf : Tendsto f atTop (𝓝 0) := by
    have l := z0.mul tf
    rw [mul_zero] at l
    exact l.congr (fun j => inv_mul_cancel_left₀ (pos j).ne' _)
  obtain ⟨k,hk⟩ := cover.exists
  have lu : Tendsto u atTop (𝓝 (B.dir z.1)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨δ,pδ,gap⟩ := (Q k).gap he
    filter_upwards [lf.eventually (gt_mem_nhds pδ)] with j hj
    rw [dist_eq_norm]
    exact gap _ hk _ ((app j).2.1 _) hj
  have h : Continuous (fun v => depth hK v B.centre) := by unfold depth;fun_prop
  have l := (((h.continuousAt.tendsto.comp lu).const_mul z.2).div_const
    (B.height z.1)).add (lim.mul tf)
  rw [← e,mul_div_cancel_right₀ _ (B.height_pos _).ne',mul_zero,add_zero] at l
  refine ⟨lu,l.congr (fun j => ?_)⟩
  exact (B.exact_depth (pos j) _ _).symm

end BoundaryFrame

end Matheron.Surface
