import ContactQuotient

/-! A least section attained on one supporting face precludes
two different homothetic scales at opposite contacts of the other
projection, unless the difference body splits. -/
open Set MeasureTheory Module Filter Polynomial Matheron.Liu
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


/-- One minimum on the first base. Its direction is independent
of the contacts on the other base. -/
structure FaceMinimum (P Q : Set E) (e : Frame) (T : Set ↥(commonPlane P Q))
    (u : X₂) : Prop where
  proj : ∀ z, (e z).1 = 0 ↔ z ∈ directions Q
  body : Body T
  inside : ∀ v ∈ P, ∃ z, {z} + T ⊆ sectionAt P (commonPlane P Q) v
  face : ∀ v ∈ P, ⟪u,frameBase e v⟫ = supportValue (frameBase e '' P) 0 u →
    ∃ z, sectionAt P (commonPlane P Q) v = {z} + T

/-- At the given axis, a contact with the volume limit and the specified
shape. The parameter r is the reciprocal of one plus the scale. -/
def ScaleContact (K P Q : Set E) (T : Set ↥(commonPlane P Q)) (r : ℝ) (i : V) : Prop :=
  ∃ (a : BaseContact K) (x y : E), x ∈ P ∧ y ∈ Q ∧ a.axis = i ∧
    (∀ z, (a.frame z).1 = 0 ↔ z ∈ directions P) ∧ a.x = (a.frame (x+y)).1 ∧
    ∃ w, sectionAt Q (commonPlane P Q) y = {w} + ((1-r)/r) • T

theorem FaceMinimum.kernel (m : FaceMinimum P Q e T u) :
    LinearMap.ker (frameBase e) = directions Q :=
  SetLike.ext fun z => m.proj z

theorem FaceMinimum.limits (m : FaceMinimum P Q e T u) (base : Body (frameBase e '' P))
    (kp : IsCompact P) (dim : finrank ℝ (commonPlane P Q) = 2)
    {r : ℝ} (pr : 0 < r) (hr : r ≤ 1) :
    (∀ t, 0 < scaleMean P (frameBase e) T u r t) ∧
    Tendsto (scaleMean P (frameBase e) T u r) atTop (𝓝 (volume.real T)) := by
  obtain ⟨le,lim⟩ := scale_at_contact base kp dim m.body.compact m.body.convex
    m.inside m.kernel u m.face pr hr
  exact ⟨fun t => lt_of_lt_of_le (vol_pos m.body) (le t),lim⟩

theorem ScaleContact.polynomial {i : V} {r : ℝ} (s : ScaleContact K P Q T r i)
    (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (sum : K = P+Q) (kp : IsCompact P) (kq : IsCompact Q)
    (dim : finrank ℝ (commonPlane P Q) = 2)
    (m : FaceMinimum P Q e T u) (base : Body (frameBase e '' P)) (hy : y ∈ Q)
    (af : Along (recentered f p) (baseAxis e u) n)
    (ag : Along (recentered g q) i l)
    (nz : lineJet (recentered g q) l i 0 ≠ 0) :
    ∃ N : ℝ[X], ∀ t : ℝ,
      N.eval t * (lineJet (recentered g q) l i ((t:ℂ) • baseAxis e u)).re =
        tiltWeight P e u (y - (p+q)) t * scaleMean P (frameBase e) T u r t := by
  obtain ⟨a,x,v,hx,hv,rfl,pa,xa,tr⟩ := s
  exact contact_polynomial hK hL fact sum kp kq dim pa m.proj base hx hv xa hy af ag nz tr

theorem tiltWeight_pos (base : Body (frameBase e '' P)) (u : X₂) (z : E) (t : ℝ) :
    0 < tiltWeight P e u z t :=
  mul_pos (base.laplace_pos _) (Real.exp_pos _)

private theorem cancel_common_jet {A B W J : ℝ → ℝ} {M N : ℝ[X]}
    (pos : ∀ t, 0 < W t) (pb : ∀ t, 0 < B t)
    (row : ∀ t, M.eval t * J t = W t * A t)
    (col : ∀ t, N.eval t * J t = W t * B t) :
    ∃ U D : ℝ[X], (∀ t, D.eval t ≠ 0) ∧ ∀ t, U.eval t / D.eval t = A t / B t := by
  have nz (t) : N.eval t * J t ≠ 0 := (col t).trans_ne (mul_pos (pos t) (pb t)).ne'
  refine ⟨M,N,fun t => left_ne_zero_of_mul (nz t),fun t => ?_⟩
  rw [← mul_div_mul_right _ _ (right_ne_zero_of_mul (nz t)),row,col,
    mul_div_mul_left _ _ (pos t).ne']

/-- Opposite axes have proportional leading jets. No interpolation
in the slope and no assumption on a quotient of means are needed. -/
theorem split_of_opposite_scales (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (sum : K = P+Q) (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q)
    (dq : finrank ℝ (directions Q) = 4) (dim : finrank ℝ (commonPlane P Q) = 2)
    (ef : UniformExpansion (recentered f p) {i | ∀ z ∈ directions Q, i z = 0})
    (eg : UniformExpansion (recentered g q) {i | ∀ z ∈ directions P, i z = 0})
    (m : FaceMinimum P Q e T u) {r s : ℝ} (ps : 0 < s) (sr : s < r) (hr : r ≤ 1)
    {i : V} (first : ScaleContact K P Q T r i) (last : ScaleContact K P Q T s (-i)) :
    Splits (K-K) := by
  have base := projected_body hK sum kp vp dq m.kernel
  obtain ⟨_,lr⟩ := m.limits base kp dim (ps.trans sr) hr
  obtain ⟨pos,ls⟩ := m.limits base kp dim ps (sr.le.trans hr)
  refine split_of_nested_scales hK sum kp vp dq dim m.body.compact m.body.convex
    (m.body.full.mono interior_subset) (vol_pos m.body) m.inside m.kernel u ps sr hr ?_ lr ls
  have src := first
  obtain ⟨a,x,y,_,hy,ax,pa,_⟩ := src
  have df : TransformDivisor K f := ⟨g,fact.analyticB,fact.left⟩
  have dg : TransformDivisor K g := ⟨f,fact.analyticA,fun v => (fact.left v).trans (mul_comm _ _)⟩
  obtain ⟨n,af,_⟩ := actual_jet hK df fact.analyticA e m.proj ef u
  obtain ⟨l,ag,nz⟩ := actual_jet hK dg fact.analyticB a.frame pa eg a.dir
  change Along _ a.axis _ at ag
  change lineJet _ _ a.axis _ ≠ 0 at nz
  rw [ax] at ag nz
  have an := analytic_recentered fact.analyticB q
  have neg (k : ℕ) (v : V) : lineJet (recentered g q) k (-i) v =
      (-1:ℂ)^k * lineJet (recentered g q) k i v := by
    have hn : (-1:ℂ) • i = -i := by ext1 w; exact neg_one_mul _
    exact (congrArg (fun w => lineJet (recentered g q) k w v) hn.symm).trans
      (lineJet_smul an k v i (-1))
  have rev : Along (recentered g q) (-i) l := by
    intro v t
    rw [show t • (-i) = (-t) • i by ext1 w; exact (mul_neg t (i w)).trans (neg_mul t (i w)).symm,ag]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg k,neg_pow]
    ring
  have nn : lineJet (recentered g q) l (-i) 0 ≠ 0 := by
    rw [neg]
    exact mul_ne_zero (by simp) nz
  obtain ⟨M,row⟩ := first.polynomial hK hL fact sum kp kq dim m base hy af ag nz
  obtain ⟨N,col⟩ := last.polynomial hK hL fact sum kp kq dim m base hy af rev nn
  refine cancel_common_jet (N := C ((-1:ℝ)^l) * N)
    (tiltWeight_pos base u (y-(p+q))) pos row ?_
  intro t
  rw [← col,neg,eval_C_mul,show (-1:ℂ)^l = ↑((-1:ℝ)^l) by simp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

end Matheron.Boundary
