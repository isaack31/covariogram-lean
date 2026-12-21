import DiffusePoles
import AngularLower
import AngularPatch

/-! A slope coordinate on a short arc. Normalization of the full
affine line is nonexpanding, including outside the selected arc. -/
open Set MeasureTheory Filter Metric Matheron.Surface
open scoped ENNReal Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
variable {D : Set X}

local notation "Axes" => OrthonormalBasis (Fin 2) ℝ X

private theorem basis_start {x : X} (hx : ‖x‖ = 1) : ∃ b : Axes, b 0 = x := by
  let v : Fin 2 → X := fun _ => x
  let I : Set (Fin 2) := {0}
  have o : Orthonormal ℝ (I.domRestrict v) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    have e : i = j := Subtype.ext ((show i.val = 0 from i.property).trans
      (show j.val = 0 from j.property).symm)
    rw [ite_eq_left e]
    change ⟪x,x⟫ = _
    rw [real_inner_self_eq_norm_sq,hx,one_pow]
  obtain ⟨b,hb⟩ := o.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ X = Fintype.card (Fin 2))
  exact ⟨b,hb 0 rfl⟩

private theorem radial_bound {x y : X} {s t : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hs : 1 ≤ s) (ht : 1 ≤ t) : dist x y ≤ dist (s • x) (t • y) := by
  have pos : 1 ≤ s*t := one_le_mul_of_one_le_of_one_le hs ht
  have h := mul_le_mul_of_nonneg_right pos (sq_nonneg ‖x-y‖)
  rw [dist_eq_norm,dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [one_mul] at h
  refine h.trans ?_
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,norm_smul,hx,hy,
    Real.norm_of_nonneg (by linarith : 0 ≤ s),Real.norm_of_nonneg (by linarith : 0 ≤ t),
    real_inner_smul_left,real_inner_smul_right]
  linarith only [sq_nonneg (s-t)]

def tilt (b : Axes) (u : X) := ⟪b 1,u⟫ / ⟪b 0,u⟫

private def pencil (b : Axes) (s : ℝ) := b 0 + s • b 1

private def locate (b : Axes) (s : ℝ) := ‖pencil b s‖⁻¹ • pencil b s

private theorem distant (b : Axes) (s : ℝ) : 1 ≤ ‖pencil b s‖ := by
  have h := abs_real_inner_le_norm (b 0) (pencil b s)
  simpa [pencil,inner_add_right,real_inner_smul_right,b.inner_eq_ite,b.norm_eq_one] using h

private theorem normalized (b : Axes) (s : ℝ) : ‖locate b s‖ = 1 ∧
    ‖pencil b s‖ • locate b s = pencil b s := by
  have p := zero_lt_one.trans_le (distant b s)
  unfold locate
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ p.ne',smul_inv_smul₀ p.ne']
  exact ⟨rfl,rfl⟩

private theorem locate_dist (b : Axes) (s t : ℝ) : dist (locate b s) (locate b t) ≤ |s-t| := by
  have l := normalized b s
  have r := normalized b t
  have h := radial_bound l.1 r.1 (distant b s) (distant b t)
  rwa [l.2,r.2,dist_eq_norm (pencil b s),
    show pencil b s - pencil b t = (s-t) • b 1 by
      unfold pencil; rw [add_sub_add_left_eq_sub,sub_smul],
    norm_smul,b.norm_eq_one,Real.norm_eq_abs,mul_one] at h

theorem tilt_axis (b : Axes) (x : X) (p : 0 < ⟪b 0,x⟫) :
    ⟪b 0,x⟫ • (b 0 + tilt b x • b 1) = x := by
  have h := b.sum_repr x
  rw [Fin.sum_univ_two,b.repr_apply_apply,b.repr_apply_apply] at h
  rw [smul_add,smul_smul,tilt,mul_div_cancel₀ _ p.ne']
  exact h

private theorem locate_slope (b : Axes) {x : X} (hx : ‖x‖ = 1) (p : 0 < ⟪b 0,x⟫) :
    locate b (tilt b x) = x := by
  have z : ⟪b 0,x⟫ • pencil b (tilt b x) = x := tilt_axis b x p
  have e := congrArg norm z
  rw [norm_smul,Real.norm_of_nonneg p.le,hx] at e
  exact (show locate b (tilt b x) = ⟪b 0,x⟫ • pencil b (tilt b x) by
    unfold locate
    rw [← eq_inv_of_mul_eq_one_left e]).trans z

private theorem coord_diff (b : Axes) (i : Fin 2) (u v : X) :
    |⟪b i,u⟫ - ⟪b i,v⟫| ≤ dist u v := by
  rw [← inner_sub_right,dist_eq_norm]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [b.norm_eq_one,one_mul])

private theorem sector (b : Axes) {x : X} (hx : x ∈ closedBall (b 0) (1/8)) :
    7/8 ≤ ⟪b 0,x⟫ ∧ |tilt b x| ≤ 1/4 := by
  have l := (coord_diff b 0 x (b 0)).trans (mem_closedBall.mp hx)
  have r := (coord_diff b 1 x (b 0)).trans (mem_closedBall.mp hx)
  norm_num [b.inner_eq_ite] at l r
  have a : 7/8 ≤ ⟪b 0,x⟫ := by linarith [(abs_le.mp l).1]
  have p : 0 < ⟪b 0,x⟫ := by linarith
  refine ⟨a,?_⟩
  rw [tilt,abs_div,abs_of_pos p,div_le_iff₀ p]
  linarith

private theorem tilt_dist (b : Axes) {x y : X} (mx : x ∈ closedBall (b 0) (1/8))
    (my : y ∈ closedBall (b 0) (1/8)) : |tilt b x - tilt b y| ≤ 2*dist x y := by
  have hx := (sector b mx).1
  obtain ⟨hy,q⟩ := sector b my
  have px : 0 < ⟪b 0,x⟫ := by linarith
  have py : 0 < ⟪b 0,y⟫ := by linarith
  have e : (tilt b x - tilt b y) * ⟪b 0,x⟫ =
      (⟪b 1,x⟫ - ⟪b 1,y⟫) - tilt b y * (⟪b 0,x⟫ - ⟪b 0,y⟫) := by
    rw [sub_mul,mul_sub,show tilt b x * ⟪b 0,x⟫ = _ from div_mul_cancel₀ _ px.ne',
      show tilt b y * ⟪b 0,y⟫ = _ from div_mul_cancel₀ _ py.ne']
    ring
  apply le_of_mul_le_mul_right _ px
  rw [← abs_of_pos px,← abs_mul,e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos px]
  have h := mul_le_mul q (coord_diff b 0 x y) (abs_nonneg _) (by norm_num)
  linarith only [h,coord_diff b 1 x y,dist_nonneg (x := x) (y := y),
    mul_le_mul_of_nonneg_left hx (dist_nonneg (x := x) (y := y))]

/-- The selected set of slopes and the comparison set have the same
uniform deficit on reflection. The centres of the zero test stay on
the actual circle of normals. -/
def DeficitOn (hD : Body D) (b : Axes) (P : AngularPatch (surface (body hD))) (θ : ℝ≥0∞) : Prop :=
  let μ := surface (body hD)
  P.x = tilt b ∧ IsCompact P.F ∧
    P.F ⊆ sphere (0:X) 1 ∧ (∀ x ∈ P.F, 7/8 ≤ ⟪b 0,x⟫ ∧ GoodPoles D x ∧ μ {x} = 0 ∧ μ {-x} = 0) ∧
    θ < 1 ∧ ∀ T ⊆ P.F, MeasurableSet T → μ (-T) ≤ θ * μ T

def AngularDeficit (hD : Body D) : Prop := ∃ b P θ, DeficitOn hD b P θ

theorem DiffusePatch.angular (hD : Body D) (h : DiffusePatch (surface (body hD))) :
    AngularDeficit hD := by
  let μ := surface (body hD)
  obtain ⟨C,θ,kc,unit,mc,ac,lt,comp⟩ := h
  obtain ⟨S,incC,k,nz,ok⟩ := regular_subset hD kc unit mc ac
  have sub := incC.trans unit
  have atom (x) (hx : x ∈ S) := ac x (incC hx)
  obtain ⟨u,hu,at_u⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae nz
    (show ∀ᵐ u ∂μ.restrict S, u ∈ (μ.restrict S).support from Measure.support_mem_ae)
  obtain ⟨b,hb⟩ := basis_start (mem_sphere_zero_iff_norm.mp (sub hu))
  let T := closedBall (b 0) (1/8) ∩ S
  have mass : μ T ≠ 0 := by
    have d := (Measure.mem_support_iff_forall _).mp at_u (closedBall (b 0) (1/8))
      (by rw [hb]; exact closedBall_mem_nhds _ (by norm_num))
    rw [Measure.restrict_apply isClosed_closedBall.measurableSet] at d
    exact d.ne'
  have p (x : X) (hx : x ∈ T) : 0 < ⟪b 0,x⟫ :=
    lt_of_lt_of_le (by norm_num) (sector b hx.1).1
  have inv (x : X) (hx : x ∈ T) : locate b (tilt b x) = x :=
    locate_slope b (mem_sphere_zero_iff_norm.mp (sub hx.2)) (p x hx)
  have bound (x : X) (hx : x ∈ T) (y : X) (hy : y ∈ T) : dist x y ≤ |tilt b x - tilt b y| := by
    have d := locate_dist b (tilt b x) (tilt b y)
    rwa [inv x hx,inv y hy] at d
  obtain ⟨F,c,inT,kf,mf,pc,low⟩ := angular_lower (k.inter_left isClosed_closedBall)
    mass (tilt b) (fun _ hx => (sector b hx.1).2.trans (by norm_num)) bound
  obtain ⟨A,δ,inc,ka,ma,pd,both⟩ := compact_share μ F kf mf
  let P : AngularPatch μ := {
    F := F
    start := A
    sub := inc
    compact := ka
    mass := ma
    atom := fun x hx => (atom x (inT (inc hx)).2).1
    x := tilt b
    loc := fun w => locate b w.re
    cont := (continuous_const.inner continuous_id).continuousOn.div
      (continuous_const.inner continuous_id).continuousOn (fun x hx => (p x (inT (inc hx))).ne')
    inv := fun x hx => inv x (inT (inc hx))
    dist_le := fun x hx w => by
      have z := locate_dist b (tilt b x) w.re
      rwa [inv x (inT (inc hx))] at z
    chart := fun x hx y hy => ⟨bound _ (inT hx) _ (inT hy),tilt_dist b (inT hx).1 (inT hy).1⟩
    δ := min δ 1
    c := c
    radius := lt_min pd zero_lt_one
    density := pc
    lower := fun x hx r pr sr => low x (inc hx) r pr (lt_min_iff.mp sr).2
    open_loss := fun x hx r pr sr => (both x hx r pr (lt_min_iff.mp sr).1).1
    closed_share := fun x hx r pr sr => (both x hx r pr (lt_min_iff.mp sr).1).2
  }
  exact ⟨b,P,θ,rfl,kf,fun _ hx => sub (inT hx).2,
    fun x hx => ⟨(sector b (inT hx).1).1,ok x (inT hx).2,atom x (inT hx).2⟩,lt,
    fun T t => comp T (fun _ hx => incC (inT (t hx)).2)⟩

end Matheron.Contact.Facet
