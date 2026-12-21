import FirstCurve
import FibreChart
import FrameCopies
import ThickRigidity

/-! A splitting criterion for a common planar template. The vertical
extension is the same in both charts, while the two horizontal frames
and translations are allowed to differ. -/
open Set MeasureTheory Module Matheron.Liu
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {K L P Q : Set E} {W : Submodule ℝ E} {T : Set ↥W} {σ : E →ₗ[ℝ] W}
    {a b : BaseContact K} {f g : V → ℂ} {p q : E}

/-- The section exposed at a is used to thicken P. The resulting fibres
contain copies of T, exact with fixed shifts on the two faces at ±b. -/
def RepeatedAt (P Q : Set E) (a b : BaseContact K) (σ : E →ₗ[ℝ] W) (T : Set ↥W) : Prop :=
  ∃ x ∈ P, ∃ y ∈ Q, a.x = (a.frame (x+y)).1 ∧
    let J := thickChart P (frameBase b.frame) σ (sectionAt Q W y)
    fits J T ∧ ∃ s d, tightFace J T b.dir s ∧ tightFace J T (-b.dir) d

/-- The base translation depends only on the chosen point of Q,
independently of any lower model for the sections. -/
theorem chart_shift (sum : K = P+Q) (b : BaseContact K)
    (ker : LinearMap.ker (frameBase b.frame) = directions Q)
    {C : Set ↥(commonPlane P Q)} (nc : C.Nonempty)
    (σ : E →ₗ[ℝ] ↥(commonPlane P Q)) {y : E} (hy : y ∈ Q) (z : E) :
    let π := frameBase b.frame
    let r := (π.prod σ) (y-z)
    Prod.fst '' (thickChart P π σ C) =
      (fun w => w - ((b.frame z).1 + r.1)) '' (Prod.fst '' (b.frame '' K)) := by
  intro π r
  have off : (b.frame z).1 + r.1 = π y := by
    change π z + π (y - z) = π y
    rw [map_sub,add_sub_cancel]
  rw [off,thick_base nc,
    congrArg (fun S => b.frame '' S) sum]
  ext u₀
  constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨_,⟨_,⟨u+y,⟨u,hu,y,hy,rfl⟩,rfl⟩,rfl⟩,?_⟩
    change π (u+y)-π y = π u
    rw [map_add,add_sub_cancel_right]
  · rintro ⟨_,⟨_,⟨_,⟨v,hv,w,hw,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    have h : w-y ∈ directions Q := Submodule.subset_span ⟨w,hw,y,hy,rfl⟩
    rw [← ker,LinearMap.mem_ker,map_sub,sub_eq_zero] at h
    exact ⟨v,hv,show π v = π (v+w) - π y by rw [map_add,h,add_sub_cancel_right]⟩

theorem RepeatedAt.chart (rep : RepeatedAt P Q a b σ T) (hK : Body K) (sum : K = P+Q)
    (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dq : finrank ℝ (directions Q) = 4) (same : W = commonPlane P Q) (dim : finrank ℝ W = 2)
    (pa : ∀ z, (a.frame z).1 = 0 ↔ z ∈ directions P)
    (pb : ∀ z, (b.frame z).1 = 0 ↔ z ∈ directions Q)
    (ret : ∀ z : W, σ z = z) (ht : 0 < volume.real T) (no : ¬ Splits (K-K)) :
    ∃ A : CrossSection a b T, A.Excess ∧ ∀ ξ : ↥W →L[ℝ] ℂ,
      A.Vertical (ξ.comp σ.toContinuousLinearMap) ξ := by
  subst W
  obtain ⟨x,hx,y,hy,eq,all,s,d,plus,minus⟩ := rep
  let π := frameBase b.frame
  let C := sectionAt Q (commonPlane P Q) y
  let J := thickChart P π σ C
  have ker : LinearMap.ker π = directions Q := SetLike.ext fun z => pb z
  have kc : IsCompact C := section_compact kq _ _
  have vc : Convex ℝ C := section_convex vq _ _
  have nc : C.Nonempty := ⟨0,by simpa [C,sectionAt] using hy⟩
  have base : Body (Prod.fst '' J) := by
    rw [show J = thickChart P π σ C from rfl,thick_base nc]
    exact projected_body hK sum kp vp dq ker
  obtain ⟨e,link⟩ := fibre_coordinates pa dim ker ret
  let r := (π.prod σ) (y - a.frame.symm (a.x,0))
  have image := fibre_thick_image sum pa ker ret hx hy eq link
  have horiz (z) : (e z).1 = (b.frame (a.frame.symm (0,z))).1 := by rw [link]; rfl
  have shift := chart_shift sum b ker nc σ hy (a.frame.symm (a.x,0))
  have det := thick_detectable hK sum kp vp dq dim ker ret kc vc nc ht all no
  refine ⟨⟨e,r,J,s,d,image,horiz,shift,base,thick_compact kp kc,all,plus,minus⟩,
    ⟨det _,det _⟩,fun ξ z => ?_⟩
  change _ = ξ (e z).2
  rw [link]
  rfl

theorem split_of_sign_curve (hK : Body K) (fact : Factorization K L f g) (sum : K = P+Q)
    (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    (same : W = commonPlane P Q) (dim : finrank ℝ W = 2) (ret : ∀ z : W, σ z = z)
    (pa : ∀ z, (a.frame z).1 = 0 ↔ z ∈ directions P)
    (pb : ∀ z, (b.frame z).1 = 0 ↔ z ∈ directions Q)
    (kt : IsCompact T) (ht : 0 < volume.real T)
    (ra : RepeatedAt P Q a b σ T) (rb : RepeatedAt Q P b a σ T)
    (ef : UniformExpansion (recentered f p) {i | ∀ z ∈ directions Q, i z = 0})
    (eg : UniformExpansion (recentered g q) {i | ∀ z ∈ directions P, i z = 0})
    {u : ℝ → ↥W →L[ℝ] ℂ} (an : AnalyticOnNhd ℝ u univ) (test : SignTest T u)
    (zero : ∀ t, (∫ y in T, Complex.exp (u t y)) = 0) : Splits (K-K) := by
  by_contra no
  have df : TransformDivisor K f := ⟨g,fact.analyticB,fact.left⟩
  have dg : TransformDivisor K g := ⟨f,fact.analyticA,fun v => (fact.left v).trans (mul_comm _ _)⟩
  obtain ⟨n,af,nf⟩ := actual_jet hK df fact.analyticA b.frame pb ef b.dir
  obtain ⟨l,ag,ng⟩ := actual_jet hK dg fact.analyticB a.frame pa eg a.dir
  obtain ⟨A,ea,va⟩ := ra.chart hK sum kp vp kq vq dq same dim pa pb ret ht no
  obtain ⟨B,eb,vb⟩ := rb.chart hK (sum.trans (add_comm _ _)) kq vq kp vp dp
    (same.trans (inf_comm _ _)) dim pb pa ret ht no
  exact A.exclusion B hK fact kt ht af ag nf ng an test zero
    (fun t => ⟨_,va (u t),vb (u t)⟩) ⟨ea,eb⟩

end Matheron.Boundary
