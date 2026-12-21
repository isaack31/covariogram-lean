import PairedArea
import ContactScales

/-! A tilted area is the product of a polynomial in the tilt and
a leading jet. The weight depends on the projected summands but is
independent of the contact chosen on the second summand. -/
open Set MeasureTheory Module Filter Polynomial Matheron.Liu Matheron.Contact
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X₂ × X₄))
variable {K L P Q : Set E} {f g : V → ℂ} {p q x y : E} {n l : ℕ}
    {a : BaseContact K} {e : Frame} {u : X₂} {T : Set ↥(commonPlane P Q)}


def realCoeffs (R : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (R.natDegree+1), C (R.coeff k).re * X^k

theorem realCoeffs_eval (R : ℂ[X]) (t : ℝ) :
    (realCoeffs R).eval t = (R.eval (t:ℂ)).re := by
  rw [eval_eq_sum_range' (p := R) (Nat.lt_succ_self _)]
  simp only [realCoeffs,eval_finsetSum,eval_C_mul,eval_pow,eval_X,
    Complex.re_sum,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]

theorem realCoeffs_degree (R : ℂ[X]) : (realCoeffs R).natDegree ≤ R.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le k).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

def tiltWeight (P : Set E) (e : Frame) (u : X₂) (z : E) (t : ℝ) : ℝ :=
  laplace (frameBase e '' P) (t • u) * Real.exp (t*⟪u,frameBase e z⟫)

/-- The change of coordinates at zero transverse frequency. -/
private theorem area_phase (hK : Body K) (sum : K = P+Q)
    (kp : IsCompact P) (kq : IsCompact Q) (dim : finrank ℝ (commonPlane P Q) = 2)
    (pa : ∀ z, (a.frame z).1 = 0 ↔ z ∈ directions P)
    (pe : ∀ z, (e z).1 = 0 ↔ z ∈ directions Q)
    (base : Body (frameBase e '' P)) (u : X₂) (hx : x ∈ P) (hy : y ∈ Q)
    (loc : a.x = (a.frame (x+y)).1) {C : Set ↥(commonPlane P Q)}
    (tr : ∃ w, sectionAt Q (commonPlane P Q) y = {w} + C) :
    ∃ c : ℝ, ∀ t : ℝ, (tiltWeight P e u y t : ℂ) *
      (tiltedMean (frameBase e '' P) u (baseArea P (frameBase e) C) t : ℂ) =
        c * fibreRatio K a.frame a.x ((t:ℂ) • baseAxis e u) := by
  obtain ⟨w,tr⟩ := tr
  let W := commonPlane P Q
  obtain ⟨U,hU⟩ := W.exists_isCompl
  let σ := W.projectionOnto U hU
  have ret : ∀ z : W, σ z = z := fun z => by
    unfold σ
    rw [Submodule.projectionOnto_apply_left]
  let π := frameBase e
  let A := sectionAt Q W y
  let J := thickChart P π σ A
  have ker : LinearMap.ker π = directions Q := SetLike.ext fun z => pe z
  have ne : A.Nonempty := ⟨0,by simpa [A,sectionAt] using hy⟩
  have top : Prod.fst '' J = π '' P := thick_base ne
  have compact : IsCompact J := thick_compact kp (section_compact kq _ _)
  have measure (t) : areaMean J u t = tiltedMean (π '' P) u (baseArea P π C) t := by
    rw [areaMean,top]
    unfold tiltedMean
    congr 1
    apply setIntegral_congr_fun base.compact.measurableSet
    rintro _ ⟨v,hv,rfl⟩
    change _ * volume.real (sliceAt (thickChart P π σ A) (π v)) =
      _ * baseArea P π C (π v)
    rw [thick_area ker ret v hv,baseArea_eq ker v hv]
    unfold area
    rw [show A = {w} + C from tr,add_left_comm,show {w} + (sectionAt P W v + C) =
      w +ᵥ (sectionAt P W v + C) by rw [singleton_add]; rfl,measureReal_def,measure_vadd]
    rfl
  obtain ⟨b,link⟩ := fibre_coordinates pa dim ker ret
  let r := (π.prod σ) (y - a.frame.symm (a.x,0))
  have image := fibre_thick_image sum pa ker ret hx hy loc link
  have hi (z) : baseAxis e u (a.frame.symm (0,z)) = (⟪u,(b z).1⟫:ℂ) := by rw [link]; rfl
  obtain ⟨c,_,scale⟩ := fibre_phase_scale (w := 0) (ℓ := 0) a.frame a.x hK b r
    image hi (fun _ => rfl) a.pos
  have shift : baseAxis e u (a.frame.symm (a.x,0)) + (⟪u,r.1⟫:ℂ) = (⟪u,π y⟫:ℂ) := by
    change (⟪u,π _⟫:ℂ) + (⟪u,π (y - a.frame.symm (a.x,0))⟫:ℂ) = _
    rw [map_sub,inner_sub_right,Complex.ofReal_sub]
    ring
  have eq (t : ℝ) : (tiltWeight P e u y t : ℂ) * (areaMean J u t : ℂ) =
      c * fibreRatio K a.frame a.x ((t:ℂ) • baseAxis e u) := by
    have sc := scale t 0
    have nz := Complex.ofReal_ne_zero.mpr (base.laplace_pos (t • u)).ne'
    have zw : (0:ℂ) • (0:V) = 0 := by ext1 z; exact zero_mul _
    have zl : (0:ℂ) • (0:↥W →L[ℝ] ℂ) = 0 := by ext1 z; exact zero_mul _
    change phaseMean J u 0 ((0:ℂ) • (0:↥W →L[ℝ] ℂ)) t = _ at sc
    rw [zl,phase_zero compact] at sc
    rw [sc,zw,add_zero,zero_mul,add_zero,shift,top,tiltWeight,Complex.ofReal_mul,
      Complex.ofReal_exp,Complex.ofReal_mul,Complex.exp_neg]
    unfold π
    field_simp
  have atZero : fibreRatio K a.frame a.x 0 = 1 := by
    simp [fibreRatio,fibreIntegral,fibreWeight,div_self (Complex.ofReal_ne_zero.mpr a.pos.ne')]
  have h := eq 0
  have axisZero : (0:ℂ) • baseAxis e u = 0 := by ext1 z; exact zero_mul _
  rw [Complex.ofReal_zero,axisZero,atZero,mul_one,← Complex.ofReal_mul] at h
  refine ⟨tiltWeight P e u y 0 * areaMean J u 0,fun t => ?_⟩
  rw [← measure t,eq t,← h]

/-- A real polynomial obtained from a single tilted row. The real
part of the leading jet can vary with both the slope and the tilt. -/
theorem contact_polynomial (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (sum : K = P+Q) (kp : IsCompact P) (kq : IsCompact Q)
    (dim : finrank ℝ (commonPlane P Q) = 2)
    (pa : ∀ z, (a.frame z).1 = 0 ↔ z ∈ directions P)
    (pe : ∀ z, (e z).1 = 0 ↔ z ∈ directions Q)
    (base : Body (frameBase e '' P)) (hx : x ∈ P) (hy : y ∈ Q)
    (loc : a.x = (a.frame (x+y)).1) {y₀ : E} (hy₀ : y₀ ∈ Q)
    (af : Along (recentered f p) (baseAxis e u) n)
    (ag : Along (recentered g q) a.axis l)
    (nz : lineJet (recentered g q) l a.axis 0 ≠ 0)
    {r : ℝ} (tr : ∃ w, sectionAt Q (commonPlane P Q) y = {w} + ((1-r)/r) • T) :
    ∃ N : ℝ[X], ∀ t : ℝ,
      N.eval t * (lineJet (recentered g q) l a.axis ((t:ℂ) • baseAxis e u)).re =
        tiltWeight P e u (y₀ - (p+q)) t * scaleMean P (frameBase e) T u r t := by
  obtain ⟨c,sc⟩ := area_phase hK sum kp kq dim pa pe base u hx hy loc tr
  obtain ⟨R,row⟩ := tilt_row fact.analyticA fact.analyticB fact.left hK
    (baseAxis_real _ _) af ag nz 0 (BaseContact.contact_limit hK a)
  have sb := (fact.shift_bounds hK hL).1
  have shift : frameBase e y₀ = frameBase e y := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (pe _).mpr (Submodule.subset_span ⟨y₀,hy₀,y,hy,rfl⟩)
  refine ⟨C (r^2*c*(l.factorial:ℝ)⁻¹) * realCoeffs (R 0),fun t => ?_⟩
  let i := baseAxis e u
  let z := fibreRatio K a.frame a.x ((t:ℂ) • i)
  let d := Real.exp (-(t*⟪u,frameBase e (p+q)⟫))
  have exp : Complex.exp (-(((t:ℂ) • i) (p+q))) = (d:ℂ) := by
    unfold d
    rw [Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_mul]
    rfl
  have wt : tiltWeight P e u (y₀ - (p+q)) t = tiltWeight P e u y t * d := by
    rw [tiltWeight,map_sub,shift,inner_sub_right,mul_sub,sub_eq_add_neg,Real.exp_add,
      tiltWeight,mul_assoc]
  obtain ⟨m,_,em⟩ := row.nonnegative hK sb (baseAxis_real _ _) (baseAxis_real _ _) t
  have prod := row.product (t:ℂ) 0
  have zw : (0:ℂ) • (0:V) = 0 := by ext1 w; exact zero_mul _
  dsimp only at prod
  rw [zw,add_zero,exp,reversedJet_zero,em] at prod
  have re : z.re * d = (l.factorial:ℝ)⁻¹ *
      (lineJet (recentered g q) l a.axis ((t:ℂ) • i)).re * m := by
    simpa only [z,i,BaseContact.axis,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      zero_mul,sub_zero,← Complex.ofReal_natCast,← Complex.ofReal_inv] using congrArg Complex.re prod
  have area := congrArg Complex.re (sc t)
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at area
  rw [eval_C_mul,realCoeffs_eval,em,Complex.ofReal_re,wt,scaleMean]
  linear_combination -r^2*d*area - r^2*c*re

end Matheron.Boundary
