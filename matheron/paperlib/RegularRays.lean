import SectionGerm

/-! Continuity in direction is a consequence of the physical rows.
The denominators in the horizontal interpolation can be chosen
locally and the order estimate holds even at complex zeros. -/
open Set MeasureTheory Filter Matheron.Boundary Matheron.Liu Matheron.Contact Matheron.Mean
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)
variable {φ : E ≃L[ℝ] Coords} {K L : Set E} {p q : E}
    {f g : V → ℂ} {a b : BaseContact K} {d l : ℕ}

theorem regular_coeff (hK : Body K) (an : AnalyticOnNhd ℂ g univ) (typ : FiniteType g)
    {P : X → ℂ → Polynomial ℂ}
    (rows : ∀ w, TiltRow K f g p q b.axis a.axis d l (axis (vertical φ w))
      (fibreRatio K a.frame a.x) (P w)) (j : ℕ) :
    JointRayGerm (fun w z => (P w z).coeff j) ∧
      Continuous (fun u : X × ℂ => (P u.1 u.2).coeff j) ∧
      ∀ w, OrderQuotient (fun z => (P w z).coeff j) := by
  let A := recentered (fibreRatio K a.frame a.x) (p+q)
  let B := reversedJet (recentered g q) a.axis l 0
  let W := axis.comp (vertical φ)
  have aa : AnalyticOnNhd ℂ A univ := analytic_recentered (fibreRatio_entire hK a) (p+q)
  have ca : Continuous A := continuous_iff_continuousAt.mpr fun x =>
    (aa x (mem_univ _)).continuousAt
  have top := analytic_recentered an q
  have ab : AnalyticOnNhd ℂ B univ := by
    rw [show B = (fun v => (l.factorial:ℂ)⁻¹ * lineJet (recentered g q) l a.axis v) from
      funext (reversedJet_zero _ _ _)]
    exact fun v hv => analyticAt_const.mul (analytic_lineJet top l a.axis v hv)
  have eq (w : X) (s z : ℂ) : A (s • b.axis + z • W w) =
      B (s • b.axis + z • W w) * (P w z).eval s := (rows w).product _ _
  have nz : B 0 ≠ 0 := by
    intro bad
    have e := eq 0 0 0
    have zero (u : V) : (0:ℂ) • u = 0 := zero_smul ℂ u
    rw [zero,zero,add_zero,bad,zero_mul] at e
    simp [A,recentered,fibreRatio,fibreIntegral,fibreWeight,
      div_self (Complex.ofReal_ne_zero.mpr a.pos.ne')] at e
  refine ⟨germ_coeff (φ := φ) aa ab nz (fun w => (rows w).degree) eq j,
    joint_coeff ca ab nz W.continuous (fun w => (rows w).degree) (fun w => (rows w).analytic) eq j,?_⟩
  have ta : FiniteType A := (finiteType_of_tilt hK (baseAxis_real a.frame a.dir)
    (a.contact_limit hK)).recenter _
  have tb : FiniteType B := by
    obtain ⟨M,R,pm,pr,bd⟩ := (typ.recenter q).jet top l a.axis
    refine ⟨‖(l.factorial:ℂ)⁻¹‖ * M,R,mul_nonneg (norm_nonneg _) pm,pr,fun v => ?_⟩
    rw [show B v = _ from reversedJet_zero _ _ _ _,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (bd _) (norm_nonneg _)
  exact fun w => row_coeff_order (rows w).degree ta tb ab nz _ (W w) (eq w) j

theorem scale_coeff {P : X → ℂ → Polynomial ℂ}
    (rows : ∀ w, TiltRow K f g p q b.axis a.axis d l (axis (vertical φ w))
      (fibreRatio K a.frame a.x) (P w)) (j : ℕ) (w : X) (c : ℝ) (z : ℂ) :
    (P (c • w) z).coeff j = (P w (z*c)).coeff j := by
  refine congrArg (fun R : Polynomial ℂ => R.coeff j) (Polynomial.funext fun u => ?_)
  exact tendsto_nhds_unique ((rows (c • w)).limit u z) ((scale_row (rows w) c).limit u z)

/-- Entire functions on the transverse lines, with control of the
angular variable and both signs of their logarithmic growth. -/
structure RayFamily (k : ℕ → ℕ) (C : Set X) (F : X → ℂ → ℂ) : Prop where
  germ : JointRayGerm F
  joint : Continuous (Function.uncurry F)
  entire : ∀ w, Differentiable ℂ (F w)
  order : ∀ w, OrderQuotient (F w)
  origin : ∀ w, F w 0 ≠ 0
  scale : ∀ w (c : ℝ) (z : ℂ), F (c • w) z = F w (z*c)
  means : ∀ w (c : ℝ), Tendsto (rayMean k (fun t => F w (t*c))) atTop (𝓝 (supportValue C 0 (c • w)))

theorem PhysicalRays.families {m : ℕ → ℕ} {C D : Set X}
    (h : PhysicalRays K f g p q m φ a b C D) (hK : Body K) (fac : Factorization K L f g) :
    ∃ F G : X → ℂ → ℂ, RayFamily m C F ∧ RayFamily m D G ∧
      ∀ w z, F w z * G w z / (F w 0 * G w 0) = Liu.ray (C+D) (axis w) z := by
  obtain ⟨d,l,_,_,all⟩ := h
  choose P Q rows other np nq prod means using all
  obtain ⟨ap,cp,op⟩ := regular_coeff hK fac.analyticB fac.typeB rows d
  obtain ⟨aq,cq,oq⟩ := regular_coeff hK fac.analyticA fac.typeA other l
  exact ⟨fun w z => (P w z).coeff d,fun w z => (Q w z).coeff l,
    ⟨ap,cp,fun w => (rows w).analytic d,op,np,scale_coeff rows d,fun w c => (means w c).1⟩,
    ⟨aq,cq,fun w => (other w).analytic l,oq,nq,scale_coeff other l,fun w c => (means w c).2⟩,prod⟩

end Matheron.DoubleTilt
