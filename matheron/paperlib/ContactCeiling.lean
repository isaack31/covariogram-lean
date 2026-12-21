import PairedArea

/-! A support bound for the product of the two leading coefficients.
Use the second contact only to evaluate a fixed shift of the
normalizer. No convergence assumption on neighbouring plane slices. -/
open Set MeasureTheory Filter Polynomial Matheron.Contact Matheron.Liu
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {K : Set E} {a b : BaseContact K} {P Q : ℂ → ℂ[X]}
    {f g : V → ℂ} {p q v : E} {d l : ℕ}

private theorem cap_price {S : Set E} (k : IsCompact S) {L U : E → ℝ}
    (c : Continuous L) (u : Continuous U) {M H : ℝ} (bd : ∀ z ∈ S, L z ≤ M)
    (top : ∀ z ∈ S, L z = M → U z < H) :
    ∃ r : ℝ, ∀ z ∈ S, U z ≤ H + r * (M - L z) := by
  let T := S ∩ {z | H ≤ U z}
  have ct : IsCompact T := k.inter_right (isClosed_le continuous_const u)
  have pos (z) (hz : z ∈ T) : 0 < M - L z :=
    sub_pos.mpr ((bd z hz.1).lt_of_ne (fun eq => (top z hz.1 eq).not_ge hz.2))
  have con : ContinuousOn (fun z => (U z-H)/(M-L z)) T :=
    (u.sub continuous_const).continuousOn.div (continuous_const.sub c).continuousOn
      (fun z hz => (pos z hz).ne')
  obtain ⟨C,hC⟩ := ct.exists_bound_of_continuousOn con
  refine ⟨max C 0,fun z hz => ?_⟩
  rcases le_total H (U z) with h|h
  · have mem : z ∈ T := ⟨hz,h⟩
    have le := (le_abs_self _).trans ((hC z mem).trans (le_max_left C 0))
    exact sub_le_iff_le_add'.mp ((div_le_iff₀ (pos z mem)).mp le)
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) (sub_nonneg.mpr (bd z hz))))

private theorem fibre_compare (hK : Body K) (a : BaseContact K) (i j : V)
    (real : ∀ z, (i z).im = 0) {B : ℝ}
    (le : ∀ z ∈ K, (a.frame z).1 = a.x → (j z).re ≤ B + (i z).re) :
    ‖fibreRatio K a.frame a.x j‖ ≤ Real.exp B * ‖fibreRatio K a.frame a.x i‖ := by
  let S := sec4 (a.frame '' K) a.x
  let z (y : X₄) := a.frame.symm (a.x,y)
  have ks : IsCompact S := sec4_compact (hK.compact.image a.frame.continuous) _
  have int : IntegrableOn (fun y => Real.exp (i (z y)).re) S :=
    (show Continuous (fun y => Real.exp (i (z y)).re) by unfold z; fun_prop).continuousOn.integrableOn_compact ks
  have eq : fibreIntegral (a.frame '' K) (fibreWeight a.frame i) a.x =
      Complex.ofReal (∫ y in S, Real.exp (i (z y)).re) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with y
    change Complex.exp (i (z y)) = _
    rw [Complex.ofReal_exp]
    exact congrArg Complex.exp (show i (z y) = ((i (z y)).re:ℂ) from Complex.ext rfl (real _))
  rw [fibreRatio,fibreRatio,eq,norm_div,norm_div,← mul_div_assoc]
  simp only [Complex.norm_real,Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (int.const_mul _) ?_
  filter_upwards [ae_restrict_mem ks.measurableSet] with y hy
  have mem : z y ∈ K := by
    obtain ⟨w,hw,eqw⟩ := hy
    unfold z
    rw [← eqw,a.frame.symm_apply_apply]
    exact hw
  change ‖Complex.exp (j (z y))‖ ≤ Real.exp B * Real.exp (i (z y)).re
  rw [Complex.norm_exp,← Real.exp_add,Real.exp_le_exp]
  exact le _ mem (by simp [z])

private theorem axis_shift (hK : Body K) (b : BaseContact K) (r : ℝ) :
    Tendsto (fun s : ℝ => exponentialTransform K (((s+r:ℝ):ℂ) • b.axis) /
      exponentialTransform K ((s:ℂ) • b.axis)) atTop (𝓝 (Real.exp (r*⟪b.dir,b.x⟫) : ℂ)) := by
  have eq : fibreRatio K b.frame b.x ((r:ℂ) • b.axis) = (Real.exp (r*⟪b.dir,b.x⟫) : ℂ) := by
    have row : fibreIntegral (b.frame '' K) (fibreWeight b.frame ((r:ℂ) • b.axis)) b.x =
        ∫ _ in sec4 (b.frame '' K) b.x, (Real.exp (r*⟪b.dir,b.x⟫) : ℂ) := by
      apply integral_congr_ae
      filter_upwards with y
      change Complex.exp ((r:ℂ) * (⟪b.dir,(b.frame (b.frame.symm (b.x,y))).1⟫:ℂ)) = _
      rw [b.frame.apply_symm_apply,Complex.ofReal_exp,Complex.ofReal_mul]
    rw [fibreRatio,row,setIntegral_const,Complex.real_smul,mul_div_cancel_left₀ _
      (Complex.ofReal_ne_zero.mpr b.pos.ne')]
  rw [← eq]
  refine (b.contact_limit hK ((r:ℂ) • b.axis)).congr (fun s => ?_)
  rw [shiftedTilt,Complex.ofReal_add,add_comm ((r:ℂ) • b.axis)]
  exact congrArg (fun z => exponentialTransform K z / exponentialTransform K ((s:ℂ) • b.axis))
    (add_smul (s:ℂ) (r:ℂ) b.axis).symm

/-- The product is bounded in terms of the height of the intersection
of the two contact fibres. Only a strict upper bound on this height is
needed. The zero-frequency factor is retained, since the jets are
normalized using the ambient transform. -/
theorem contact_ceiling (hK : Body K)
    (row : TiltRow K f g p q b.axis a.axis d l (Liu.axis v) (fibreRatio K a.frame a.x) P)
    (other : TiltRow K g f q p a.axis b.axis l d (Liu.axis v) (fibreRatio K b.frame b.x) Q)
    (ag : Along (recentered g q) a.axis l) {H : ℝ}
    (upper : ∀ z ∈ K, (a.frame z).1 = a.x → (b.frame z).1 = b.x → ⟪v,z⟫ < H)
    {t : ℝ} (pt : 0 < t) :
    ‖(P t).coeff d‖ * ‖(Q t).coeff l‖ ≤
      Real.exp ((H - ⟪v,p+q⟫)*t) * (‖(P 0).coeff d‖ * ‖(Q 0).coeff l‖) := by
  let M := b.body.support 0 b.dir
  have height : M = ⟪b.dir,b.x⟫ := by
    obtain ⟨y,hy,eq,_⟩ := b.body.max_support 0 b.dir
    rw [sub_zero] at eq
    exact eq.trans (by rw [b.unique y hy eq.symm])
  let S := K ∩ {z | (a.frame z).1 = a.x}
  have ks : IsCompact S := hK.compact.inter_right
    (isClosed_eq (continuous_fst.comp a.frame.continuous) continuous_const)
  have im (z) (hz : z ∈ S) : (b.frame z).1 ∈ Prod.fst '' (b.frame '' K) :=
    ⟨_,⟨z,hz.1,rfl⟩,rfl⟩
  obtain ⟨r,cap⟩ := cap_price (M := M) (H := H) (L := fun z => ⟪b.dir,(b.frame z).1⟫)
    (U := fun z => ⟪v,z⟫) ks (by fun_prop) (by fun_prop)
    (fun z hz => by simpa only [sub_zero] using! b.body.le_support 0 b.dir (im z hz))
    (fun z hz eq => upper z hz.1 hz.2 (b.unique _ (im z hz) eq))
  let R := r*t
  let m (s : ℝ) := (s:ℂ) • b.axis
  let w := (t:ℂ) • Liu.axis v
  let Z := fibreRatio K a.frame a.x
  have small (s : ℝ) : ‖Z (m (s+R)+w)‖ ≤ Real.exp (H*t+R*M) * ‖Z (m s)‖ := by
    apply fibre_compare hK a
    · intro z
      change ((s:ℂ)*(⟪b.dir,(b.frame z).1⟫:ℂ)).im = 0
      simp
    · intro z hz ha
      change (((↑(s+R):ℂ)*(⟪b.dir,(b.frame z).1⟫:ℂ)) + (t:ℂ)*(⟪v,z⟫:ℂ)).re ≤
        _ + ((s:ℂ)*(⟪b.dir,(b.frame z).1⟫:ℂ)).re
      simp only [← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_re]
      unfold R
      linarith only [mul_le_mul_of_nonneg_right (cap z ⟨hz,ha⟩) pt.le]
  have zero := row.paired_limit other ag 0
  simp only [show (0:ℂ) • Liu.axis v = 0 from zero_smul ℂ (Liu.axis v),add_zero,zero_apply,neg_zero,Complex.exp_zero,mul_one] at zero
  have shift := axis_shift hK b R
  rw [← height] at shift
  have lt := ((row.paired_limit other ag t).comp
    (tendsto_atTop_add_const_right atTop R tendsto_id)).mul shift
  have nz (s : ℝ) : exponentialTransform K (m s) ≠ 0 := by
    obtain ⟨u,eu⟩ := baseAxis_real b.frame b.dir
    unfold m BaseContact.axis
    rw [eu,axis_scale,real_normalizer]
    exact Complex.ofReal_ne_zero.mpr (hK.laplace_pos _).ne'
  let A := Real.exp ((H - ⟪v,p+q⟫)*t) * Real.exp (R*M)
  have le : ‖(P t).coeff d * (Q t).coeff l * (Real.exp (R*M) : ℂ)‖ ≤
      A * ‖(P 0).coeff d * (Q 0).coeff l‖ := by
    refine le_of_tendsto_of_tendsto lt.norm (zero.norm.const_mul A) (Eventually.of_forall fun s => ?_)
    change ‖Z (m (s+R)+w) * Complex.exp (-(w (p+q))) / exponentialTransform K (m (s+R)) *
      (exponentialTransform K (m (s+R)) / exponentialTransform K (m s))‖ ≤
      A * ‖Z (m s) / exponentialTransform K (m s)‖
    rw [div_mul_div_cancel₀ (nz _),norm_div,norm_div,norm_mul,Complex.norm_exp,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_right (small s) (Real.exp_pos _).le).trans_eq ?_
    have h : (-(w (p+q))).re = -(t*⟪v,p+q⟫) := by
      change (-((t:ℂ)*(⟪v,p+q⟫:ℂ))).re = _
      rw [← Complex.ofReal_mul,Complex.neg_re,Complex.ofReal_re]
    unfold A
    rw [h,mul_right_comm,← Real.exp_add,← Real.exp_add]
    congr 2
    ring
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,A] at le
  rw [mul_right_comm _ (Real.exp (R*M))] at le
  exact (mul_le_mul_iff_left₀ (Real.exp_pos _)).mp le

end Matheron.Boundary
