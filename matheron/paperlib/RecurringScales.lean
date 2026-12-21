import OppositeScales

/-! No relation between the two sets of slopes is assumed.
A nonzero top jet can lose degree at only finitely many slopes.
The remaining contacts give the interpolation identities. -/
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


theorem regular_slopes {H : Set V} (S : SlopeChart H)
    (an : AnalyticOnNhd ℂ g univ) (uni : UniformExpansion g H)
    {i v : V} (hi : i ∈ H) (nz : lineJet g l i v ≠ 0) :
    {r : ℝ | lineJet g l (S.dir (r:ℂ)) v = 0}.Finite := by
  obtain ⟨_,pol⟩ := S.jet_polynomials uni l
  obtain ⟨p,_,ep⟩ := pol v
  by_contra inf
  have zero : p = 0 := by
    refine eq_of_infinite_eval_eq _ _ ((Set.Infinite.image
      Complex.ofReal_injective.injOn inf).mono ?_)
    rintro _ ⟨r,hr,rfl⟩
    change p.eval _ = (0 : ℂ[X]).eval _
    rw [ep,eval_zero]
    exact hr
  apply nz
  have eq := S.extend an (k := l) (u := v) (v := v) (c := 0)
    (fun z => by rw [mul_zero,← ep,zero,eval_zero]) i hi
  simpa only [mul_zero] using eq

/-- Once a scale occurs at infinitely many slopes, every other
homothetic scale is confined to one finite exceptional set.
The minimum in the first projection need only be attained on one face. -/
theorem finite_exceptional_scales (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (sum : K = P+Q) (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q)
    (dq : finrank ℝ (directions Q) = 4) (dim : finrank ℝ (commonPlane P Q) = 2)
    (ef : UniformExpansion (recentered f p) {i | ∀ z ∈ directions Q, i z = 0})
    (eg : UniformExpansion (recentered g q) {i | ∀ z ∈ directions P, i z = 0})
    (m : FaceMinimum P Q e T u) (fail : ¬ Splits (K-K)) {s : ℝ} (ps : 0 < s) (hs : s ≤ 1)
    (S : SlopeChart {i | ∀ z ∈ directions P, i z = 0})
    (last : {z : ℝ | ScaleContact K P Q T s (S.dir z)}.Infinite) :
    {z : ℝ | ∃ r ∈ Ioc (0:ℝ) 1, r ≠ s ∧ ScaleContact K P Q T r (S.dir z)}.Finite := by
  classical
  have base := projected_body hK sum kp vp dq m.kernel
  have df : TransformDivisor K f := ⟨g,fact.analyticB,fact.left⟩
  have dg : TransformDivisor K g := ⟨f,fact.analyticA,fun v => (fact.left v).trans (mul_comm _ _)⟩
  obtain ⟨n,af,_⟩ := actual_jet hK df fact.analyticA e m.proj ef u
  have unit := (dg.recenter q).unit hK
  obtain ⟨l,ag,i,hi,v,nz⟩ := effective_degree eg unit ⟨_,S.slope 0⟩
  have an := analytic_recentered fact.analyticB q
  have finite := regular_slopes S an eg hi nz
  apply finite.subset
  rintro z ⟨r,⟨pr,hr⟩,ne,hz⟩
  by_contra hv
  have inf := last.sdiff (finite.union (finite_singleton z))
  have src := hz
  obtain ⟨_,_,y,_,hy,_⟩ := src
  let r' (w : ℝ) := if w = z then r else s
  let U := {w : ℝ | ScaleContact K P Q T s (S.dir w)} \
    ({w : ℝ | lineJet (recentered g q) l (S.dir (w:ℂ)) v = 0} ∪ {z})
  let Vt (t : ℝ) := (t:ℂ) • baseAxis e u
  let G (w t : ℝ) := (lineJet (recentered g q) l (S.dir w) (Vt t)).re
  let W := tiltWeight P e u (y-(p+q))
  have data (w : ℝ) (hw : w ∈ insert z U) :
      ∃ N : ℝ[X], ∀ t, N.eval t * G w t =
        W t * scaleMean P (frameBase e) T u (r' w) t := by
    have pair : ScaleContact K P Q T (r' w) (S.dir w) ∧
        lineJet (recentered g q) l (S.dir w) v ≠ 0 := by
      rcases hw with eq|hw
      · subst w
        simpa only [r',ite_true] using And.intro
          (show ScaleContact K P Q T r (S.dir z) from hz)
          (show lineJet (recentered g q) l (S.dir z) v ≠ 0 from hv)
      have away : w ≠ z := fun eq => hw.2 (.inr eq)
      rw [show r' w = s from ite_eq_right away]
      exact ⟨hw.1,fun bad => hw.2 (.inl bad)⟩
    have real : ∃ t, S.dir w = axis t := by
      obtain ⟨b,_,_,_,_,ax,_⟩ := pair.1
      rw [← ax]
      exact baseAxis_real _ _
    have along := ag _ (S.slope w)
    have top := along.top_at_origin hK (dg.recenter q) an real pair.2
    exact pair.1.polynomial hK hL fact sum kp kq dim m base hy af along top
  choose! N eq using data
  obtain ⟨D,pol⟩ := S.jet_polynomials eg l
  choose R deg ev using pol
  obtain ⟨pos,_⟩ := m.limits base kp dim ps hs
  suffices rows : ScaleRows (scaleMean P (frameBase e) T u r) (scaleMean P (frameBase e) T u s) by
    apply fail
    rcases ne.lt_or_gt with lt|gt
    · exact split_of_scale_contacts hK sum kp vp dq dim m.body.compact m.body.convex
        (vol_pos m.body) m.inside m.kernel u m.face pr lt hs (.inr rows)
    exact split_of_scale_contacts hK sum kp vp dq dim m.body.compact m.body.convex
      (vol_pos m.body) m.inside m.kernel u m.face ps gt hr (.inl rows)
  refine ScaleRows.of_contacts (S := U) inf z (fun w t => (N w).eval t) G
    (fun _ => 1) (fun _ => 1) W (fun _ => 1) N
    (fun t => realCoeffs (R (Vt t))) D
    (fun _ => (realCoeffs_degree _).trans (deg _)) ?_ ?_ (fun t => (pos t).ne')
    (fun _ _ _ => (one_mul _).symm) ?_ ?_ ?_
  · intro t
    rw [one_mul]
    exact (tiltWeight_pos base _ _ _).ne'
  · intros
    simp
  · intro w _ t
    rw [one_mul,realCoeffs_eval,ev]
  · intro w hw t
    have away : w ≠ z := fun e => hw.2 (.inr e)
    rw [one_mul,eq w (mem_insert_of_mem z hw),show r' w = s from ite_eq_right away]
  intro t
  rw [one_mul,eq z (mem_insert z U),show r' z = r from ite_eq_left rfl]

end Matheron.Boundary
