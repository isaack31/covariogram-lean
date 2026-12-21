import CurveSplit
import AxisEnvelope
import NegativeRow
import PointCorner
import QuadMean

/-! Every pair of base contacts with the section-volume limits
gives positive area in the common plane. A leading coefficient drop
would force a singleton and incompatible tilted area gains. -/
open Set MeasureTheory Module Filter Polynomial Matheron.Liu
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {K L P Q : Set E} {W : Submodule ℝ E} {σ : E →ₗ[ℝ] W}
    {a b : BaseContact K} {f g Z : V → ℂ} {p q x y : E} {n l : ℕ}
    {R S : ℂ → ℂ[X]}

theorem phase_zero {J : Set (X₂ × ↥W)} (k : IsCompact J) (u : X₂) (t : ℝ) :
    phaseMean J u 0 0 t = (areaMean J u t : ℂ) := by
  apply Complex.ext
  · change Complex.reCLM (phaseMean J u 0 0 t) = _
    rw [phaseMean_part k,Complex.ofReal_re]
    simp [sectionMean,areaMean]
    have val : sectionTest J 0 (fun _ => 1) = fun x => volume.real (sliceAt J x) := by
      funext x
      simp [sectionTest]
    rw [val]
  · change Complex.imCLM (phaseMean J u 0 0 t) = _
    rw [phaseMean_part k,Complex.ofReal_im]
    simp [sectionMean,sectionTest,tiltedMean]

/-- At the exposed point of the second base a segment has zero area,
but contraction towards a full section retains a first-order term. -/
private theorem thin_mean (hK : Body K) (sum : K = P+Q)
    (kp : IsCompact P) (vp : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (same : W = commonPlane P Q) (dim : finrank ℝ W = 2)
    (pb : ∀ z, (b.frame z).1 = 0 ↔ z ∈ directions Q)
    (ret : ∀ z : W, σ z = z) (hx : x ∈ P) (hy : y ∈ Q) (loc : b.x = (b.frame (x+y)).1)
    {C : Set W} (kc : IsCompact C) (vc : Convex ℝ C) (nc : C.Nonempty) :
    let J := thickChart P (frameBase b.frame) σ C
    (volume.real (sectionAt P W x + C) = 0 →
      Tendsto (fun t => phaseMean J b.dir 0 0 t) atTop (𝓝 0)) ∧
    ((sectionAt P W x + C).Nontrivial →
      ¬ Tendsto (fun t : ℝ => (t:ℂ) * phaseMean J b.dir 0 0 t) atTop (𝓝 0)) := by
  subst W
  let π := frameBase b.frame
  intro J
  have ker : LinearMap.ker π = directions Q := SetLike.ext fun z => pb z
  have baseEq : Prod.fst '' J = π '' P := thick_base nc
  have base : Body (Prod.fst '' J) := baseEq.symm ▸ projected_body hK sum kp vp dq ker
  have k : IsCompact J := thick_compact kp kc
  have mem : π x ∈ Prod.fst '' J := baseEq.symm ▸ mem_image_of_mem π hx
  have exposed (z) (hz : z ∈ Prod.fst '' J) (le : ⟪b.dir,π x⟫ ≤ ⟪b.dir,z⟫) : z = π x :=
    contact_exposed sum hy loc z (baseEq ▸ hz) le
  have top (z) (hz : z ∈ Prod.fst '' J) : ⟪b.dir,z⟫ ≤ ⟪b.dir,π x⟫ := by
    by_contra! h
    exact h.ne (congrArg (fun w => ⟪b.dir,w⟫) (exposed _ hz h.le)).symm
  constructor
  · intro zero
    have mi : Tendsto (areaMean J b.dir) atTop (𝓝 0) := by
      have i := excessMass_integrable k (∅ : Set ↥(commonPlane P Q))
      unfold excessMass at i
      simp only [measureReal_empty,sub_zero] at i
      refine tilted_face_limit base b.dir i (fun _ _ => measureReal_nonneg) ?_ ?_
      · intro r _
        have e : {z | z ∈ Prod.fst '' J ∧ r ≤ volume.real (sliceAt J z)} =
            π '' {z | z ∈ P ∧ r ≤ area P C z} := by
          ext z
          rw [mem_ofPred_eq,baseEq]
          constructor
          · rintro ⟨⟨w,hw,rfl⟩,le⟩
            exact ⟨w,⟨hw,by rwa [← thick_area ker ret w hw]⟩,rfl⟩
          · rintro ⟨w,⟨hw,le⟩,rfl⟩
            exact ⟨⟨w,hw,rfl⟩,le.trans_eq (thick_area ker ret w hw).symm⟩
        rw [e]
        exact (compact_superlevel kp kc r).image π.continuous_of_finiteDimensional
      · intro z hz h
        have l := base.le_support 0 b.dir mem
        rw [sub_zero] at l
        change _ ≤ base.support 0 b.dir at l
        rw [← h] at l
        rw [exposed _ hz l]
        exact (thick_area ker ret x hx).le.trans zero.le
    simp_rw [phase_zero k]
    simpa only [Complex.ofReal_zero,Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp mi
  intro two fast
  have several : (sliceAt J (π x)).Nontrivial := by
    change (sliceAt (thickChart P π σ C) (π x)).Nontrivial
    rw [thick_slice ker ret x hx]
    obtain ⟨u,hu,v,hv,ne⟩ := two
    exact ⟨σ x+u,⟨u,hu,rfl⟩,σ x+v,⟨v,hv,rfl⟩,fun e => ne (add_left_cancel e)⟩
  obtain ⟨w,hw,full⟩ := thick_interior hK sum vp dq dim ker ret nc
  obtain ⟨c,hc,lb⟩ := single_contact base k (thick_convex vp vc) dim mem top several hw full
  apply hc.not_ge
  have re := (Complex.continuous_re.tendsto 0).comp fast
  rw [Complex.zero_re] at re
  apply ge_of_tendsto re
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
  simpa only [Function.comp_apply,phase_zero k,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] using lb t ht

/-- The order refers to the tilt on the base of P with the section
of Q held fixed. This definition contains no transform factors. -/
def QuadraticTrace (P Q : Set E) (σ : E →ₗ[ℝ] W) (b : BaseContact K) (y : E) : Prop :=
  let J := thickChart P (frameBase b.frame) σ (sectionAt Q W y)
  (∃ r : ℝ, 0 < r ∧ Tendsto (fun t : ℝ => t^2 * areaMean J b.dir t) atTop (𝓝 r)) ∧
    ∃ B, ∀ᶠ t : ℝ in atTop, t^2 * areaMean J b.dir (-t) ≤ B

/-- The measured asymptotic from the two orders of the contact limit
can be weighted by t when the first row loses its leading term. -/
theorem leading_at_thin (hK : Body K) (sum : K = P+Q)
    (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dq : finrank ℝ (directions Q) = 4) (same : W = commonPlane P Q) (dim : finrank ℝ W = 2)
    (pa : ∀ z, (a.frame z).1 = 0 ↔ z ∈ directions P)
    (pb : ∀ z, (b.frame z).1 = 0 ↔ z ∈ directions Q)
    (ret : ∀ z : W, σ z = z) (hx : x ∈ P) (hy : y ∈ Q)
    (xa : a.x = (a.frame (x+y)).1) (xb : b.x = (b.frame (x+y)).1)
    (row : TiltRow K f g p q b.axis a.axis n l 0 (fibreRatio K a.frame a.x) R)
    (other : TiltRow K g f q p a.axis b.axis l n 0 Z S)
    (prodK : ∀ v, exponentialTransform K v = f v * g v)
    (sb : ShiftBound f) (sg : ShiftBound g) (af : Along (recentered f p) b.axis n)
    (nf : lineJet (recentered f p) n b.axis 0 ≠ 0) (ag : Along (recentered g q) a.axis l) :
    ((sectionAt P W x + sectionAt Q W y).Nontrivial → (R 0).coeff n ≠ 0) ∧
    (volume.real (sectionAt P W x + sectionAt Q W y) = 0 →
      (R 0).coeff n * (S 0).coeff l = 0) ∧
    ((R 0).coeff n = 0 → (R 0).coeff (n-1) = 0 ∧ (R 0).coeff (n-1-1) ≠ 0 ∧
      (S 0).coeff l ≠ 0 ∧ QuadraticTrace P Q σ b y) := by
  subst W
  let π := frameBase b.frame
  let C := sectionAt Q (commonPlane P Q) y
  let J := thickChart P π σ C
  have ker : LinearMap.ker π = directions Q := SetLike.ext fun z => pb z
  have nc : C.Nonempty := ⟨0,by simpa [C,sectionAt] using hy⟩
  obtain ⟨slow,notFast⟩ := thin_mean hK sum kp vp dq rfl dim pb ret hx hy xb
    (section_compact kq _ _) (section_convex vq _ _) nc
  obtain ⟨e,link⟩ := fibre_coordinates pa dim ker ret
  let r := (π.prod σ) (y - a.frame.symm (a.x,0))
  have image := fibre_thick_image sum pa ker ret hx hy xa link
  have hi (z) : b.axis (a.frame.symm (0,z)) = (⟪b.dir,(e z).1⟫:ℂ) := by rw [link]; rfl
  have shift := chart_shift sum b ker nc σ hy (a.frame.symm (a.x,0))
  have normal := b.normalizer shift
  have mass := axis_mass b.frame hK b.body b.x _ b.unique b.pos b.avg shift
  rw [inner_add_right,Complex.ofReal_add] at mass
  obtain ⟨m,nm,lim⟩ := mass
  obtain ⟨c,nc',scale⟩ := fibre_phase_scale (w := 0) (ℓ := 0) a.frame a.x hK e r
    image hi (fun _ => rfl) a.pos
  have transfer {w : ℝ → ℂ} {d : ℂ}
      (h : Tendsto (fun t : ℝ => w t * revSum (R 0).coeff n t⁻¹) atTop (𝓝 d)) :
      Tendsto (fun t : ℝ => w t * phaseMean J b.dir 0 0 t)
        atTop (𝓝 (c * (d * (S 0).coeff l * m))) := by
    refine (((row.weighted_limit other ag 0 h).mul lim).const_mul c).congr' ?_
    filter_upwards [lim.eventually_ne nm] with t ht
    have ne : exponentialTransform K ((t:ℂ) • b.axis) ≠ 0 :=
      right_ne_zero_of_mul (show _ * exponentialTransform K ((t:ℂ) • b.axis) ≠ 0 from ht)
    have e0 := scale t 0
    have zw : (0:ℂ) • (0:V) = 0 := by ext1 z; exact zero_mul _
    have zl : (0:ℂ) • (0:↥(commonPlane P Q) →L[ℝ] ℂ) = 0 := by ext1 z; exact zero_mul _
    simp only [zl,zw,add_zero,zero_mul] at e0
    change c * (w t * (_ / exponentialTransform K ((t:ℂ) • b.axis)) *
      (_ * Complex.exp (-((t:ℂ) * (b.axis (a.frame.symm (a.x,0)) + (⟪b.dir,r.1⟫:ℂ)))) *
      exponentialTransform K ((t:ℂ) • b.axis))) = _
    dsimp only [J,π,C]
    rw [e0,zw,add_zero,zero_apply,neg_zero,Complex.exp_zero,mul_one]
    field_simp
    ring
  constructor
  · intro two h
    have fast := transfer (w := fun t => t) (row.flat hK sb
      (baseAxis_real _ _) (baseAxis_real _ _) af nf h)
    rw [zero_mul,zero_mul,mul_zero] at fast
    exact notFast two fast
  constructor
  · intro zero
    have cts : Continuous (revSum (R 0).coeff n) := by unfold revSum; fun_prop
    have tend := (cts.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [revSum_zero] at tend
    have lim' := transfer (w := fun _ => 1) (d := (R 0).coeff n)
      (by simpa only [one_mul,Function.comp_def] using tend)
    simp only [one_mul] at lim'
    have h := tendsto_nhds_unique lim' (slow zero)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left nc')).resolve_right nm

  intro drop
  obtain ⟨pred,quad⟩ := row.quadratic hK sb (baseAxis_real _ _) (baseAxis_real _ _) af nf drop
  let d := c * ((R 0).coeff (n-1-1) * (S 0).coeff l * m)
  have limR : Tendsto (fun t : ℝ => t^2 * areaMean J b.dir t) atTop (𝓝 d.re) := by
    refine ((Complex.continuous_re.tendsto d).comp (transfer (w := fun t => (t:ℂ)^2)
      quad)).congr' ?_
    filter_upwards with t
    rw [Function.comp_apply,phase_zero (thick_compact kp (section_compact kq _ _)),
      ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  obtain ⟨y₀,hy₀,full⟩ := thick_interior hK sum vp dq dim ker ret nc
  have base : Body (Prod.fst '' J) := by
    rw [show Prod.fst '' J = π '' P from thick_base nc]
    exact projected_body hK sum kp vp dq ker
  obtain ⟨b₀,pb₀,lower⟩ := quadratic_contact base
    (thick_compact kp (section_compact kq _ _))
    (thick_convex vp (section_convex vq _ _)) dim hy₀ full b.dir
  have pos := pb₀.trans_le (ge_of_tendsto limR
    ((eventually_ge_atTop (2:ℝ)).mono fun t ht => lower t ht))
  have nz : d ≠ 0 := fun h => pos.ne' (by rw [h,Complex.zero_re])
  have pair := left_ne_zero_of_mul (right_ne_zero_of_mul nz)
  refine ⟨pred,left_ne_zero_of_mul pair,right_ne_zero_of_mul pair,⟨d.re,pos,limR⟩,?_⟩
  obtain ⟨M,hd⟩ := row.negative_bound prodK (baseAxis_real _ _) (baseAxis_real _ _)
    sg af nf ag drop pred
  refine b.transfer_negative hK (c := c) ?_ hd
  intro t
  have e0 := scale t 0
  have zw : (0:ℂ) • (0:V) = 0 := by ext1 z; exact zero_mul _
  have zl : (0:ℂ) • (0:↥(commonPlane P Q) →L[ℝ] ℂ) = 0 := by ext1 z; exact zero_mul _
  simp only [zl,zw,add_zero,zero_mul] at e0
  have normal' := normal t
  rw [inner_add_right,Complex.ofReal_add] at normal'
  change (laplace (Prod.fst '' (thickChart P π σ (sectionAt Q (commonPlane P Q) y)))
      (t • b.dir) : ℂ)⁻¹ *
    Complex.exp (-((t:ℂ) * (b.axis (a.frame.symm (a.x,0)) + (⟪b.dir,r.1⟫:ℂ)))) = _ at normal'
  rw [← phase_zero (thick_compact kp (section_compact kq _ _)),e0,div_eq_inv_mul,← normal']
  ring

theorem BaseContact.contact_limit (hK : Body K) (c : BaseContact K) (v : V) :
    Tendsto (fun t => shiftedTilt K c.axis t v) atTop (𝓝 (fibreRatio K c.frame c.x v)) :=
  shifted_fibre_limit c.frame hK c.body c.dir c.x c.unique c.pos c.avg v

theorem nonzero_at_contact (hK : Body K) (sum : K = P+Q)
    (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4) (same : W = commonPlane P Q) (dim : finrank ℝ W = 2)
    (pa : ∀ z, (a.frame z).1 = 0 ↔ z ∈ directions P)
    (pb : ∀ z, (b.frame z).1 = 0 ↔ z ∈ directions Q)
    (ret : ∀ z : W, σ z = z) (hx : x ∈ P) (hy : y ∈ Q)
    (xa : a.x = (a.frame (x+y)).1) (xb : b.x = (b.frame (x+y)).1)
    (row : TiltRow K f g p q b.axis a.axis n l 0 (fibreRatio K a.frame a.x) R)
    (other : TiltRow K g f q p a.axis b.axis l n 0 Z S)
    (prodK : ∀ v, exponentialTransform K v = f v * g v)
    (sb : ShiftBound f) (sg : ShiftBound g) (af : Along (recentered f p) b.axis n)
    (nf : lineJet (recentered f p) n b.axis 0 ≠ 0) (ag : Along (recentered g q) a.axis l) :
    (R 0).coeff n ≠ 0 := by
  intro drop
  have info := leading_at_thin hK sum kp vp kq vq dq same dim pa pb ret hx hy xa xb
    row other prodK sb sg af nf ag
  obtain ⟨_,_,nz,⟨r,_,lim⟩,B,hd⟩ := info.2.2 drop
  exact no_point_corner hK sum kp vp kq vq dp dq same dim pa pb ret hx hy xa
    prodK sb sg af ag other nz (fun two => info.1 two drop)
    (B := r+1) (C := B) (lim.eventually (ge_mem_nhds (lt_add_one _))) hd

/-- At every pair of contacts with the defining volume limits the
sum of the exposed sections has positive area. No assumption on
their dimensions or on opposite faces is required. -/
theorem contact_area_pos (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (sum : K = P+Q) (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    (same : W = commonPlane P Q) (dim : finrank ℝ W = 2) (ret : ∀ z : W, σ z = z)
    (pa : ∀ z, (a.frame z).1 = 0 ↔ z ∈ directions P)
    (pb : ∀ z, (b.frame z).1 = 0 ↔ z ∈ directions Q)
    (ef : UniformExpansion (recentered f p) {i | ∀ z ∈ directions Q, i z = 0})
    (eg : UniformExpansion (recentered g q) {i | ∀ z ∈ directions P, i z = 0})
    (hx : x ∈ P) (hy : y ∈ Q) (xa : a.x = (a.frame (x+y)).1) (xb : b.x = (b.frame (x+y)).1) :
    0 < volume.real (sectionAt P W x + sectionAt Q W y) := by
  by_contra! h
  have zero := le_antisymm h measureReal_nonneg
  have df : TransformDivisor K f := ⟨g,fact.analyticB,fact.left⟩
  have dg : TransformDivisor K g := ⟨f,fact.analyticA,fun v => (fact.left v).trans (mul_comm _ _)⟩
  obtain ⟨n,af,nf⟩ := actual_jet hK df fact.analyticA b.frame pb ef b.dir
  obtain ⟨l,ag,ng⟩ := actual_jet hK dg fact.analyticB a.frame pa eg a.dir
  obtain ⟨R,S,r,s⟩ := fact.paired_rows hK (baseAxis_real b.frame b.dir)
    (baseAxis_real a.frame a.dir) af ag nf ng 0 (BaseContact.contact_limit hK a) (BaseContact.contact_limit hK b)
  obtain ⟨sf,sg⟩ := fact.shift_bounds hK hL
  have cross := (leading_at_thin hK sum kp vp kq vq dq same dim pa pb ret
    hx hy xa xb r s fact.left sf sg af nf ag).2.1 zero
  apply mul_ne_zero (nonzero_at_contact hK sum kp vp kq vq dp dq same dim pa pb ret
    hx hy xa xb r s fact.left sf sg af nf ag) _ cross
  rw [add_comm x y] at xa xb
  exact nonzero_at_contact hK (sum.trans (add_comm _ _)) kq vq kp vp dq dp
    (same.trans (inf_comm _ _)) dim pb pa ret hy hx xb xa s r
    (fun v => (fact.left v).trans (mul_comm _ _)) sg sf ag ng af

end Matheron.Boundary
