import RadialScale
import PlaneCharts
import PlanarRadius
import SpectralPairs

/-! The radial laws for actual origin-symmetric nonpolygonal bodies. -/
open Set MeasureTheory ConvexBody Matheron.Mean Matheron.FourRays Matheron.Boundary
open scoped Real Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Spectrum

variable {K : Figure}

theorem support_eq (K : Figure) (u : Plane) :
    K.innerSupportFun u = supportValue (K : Set Plane) 0 u := by
  change sSup ((fun x => ⟪x,u⟫) '' (K : Set Plane)) = _
  simp only [supportValue,sub_zero,real_inner_comm u]

/-- A support-normalized projection gives the transform of the actual
chord lengths, with a single positive Jacobian in each direction. -/
theorem axis_profile (body : Body (K : Set Plane)) (sym : -(K : Set Plane) = K)
    {u : Plane} (hu : u ≠ 0) :
    0 < K.innerSupportFun u ∧ ∃ e : Plane ≃L[ℝ] (ℝ × ℝ),
      (∀ p, (e p).1 = ⟪u,p⟫ / K.innerSupportFun u) ∧ Panel (e '' (K : Set Plane)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, Fibre.laplace (K : Set Plane) (frequency u t) =
        ↑(c * Corner.profileRay (width (e '' (K : Set Plane))) (t*(K.innerSupportFun u*π))) := by
  rw [support_eq]
  let h := supportValue (K : Set Plane) 0 u
  obtain ⟨pos,e,axis,panel⟩ := panel_axis body sym hu
  obtain ⟨c,pc,eq⟩ := area_chart body e (μ := e) (t := 0) (h := 1) (by intro p; simp)
  refine ⟨pos,e,axis,panel,c,pc,fun t => ?_⟩
  have tr := eq (t*(h*π))
  rw [div_one,panel.transform,← Complex.ofReal_mul] at tr
  refine Eq.trans ?_ tr
  unfold Fibre.laplace areaRay
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change Complex.exp (Complex.I * (↑(π*t):ℂ) * (⟪u,x⟫ : ℂ)) =
    Complex.exp (↑(t*(h*π)*(Real.cos 0*(e x).1+Real.sin 0*(e x).2))*Complex.I)
  have scale : t*(h*π)*(⟪u,x⟫ / h) = π*t*⟪u,x⟫ := by
    have nz : h ≠ 0 := pos.ne'
    field_simp
  rw [Real.cos_zero,Real.sin_zero,one_mul,zero_mul,add_zero,axis,scale]
  simp only [Complex.ofReal_mul]
  congr 1
  ring

private theorem on_axis (body : Body (K : Set Plane)) (sym : -(K : Set Plane) = K)
    (bad : ¬ FiniteHull (K : Set Plane)) {u : Plane} (hu : u ≠ 0) :
    ChordLaw (fun t => Fibre.laplace (K : Set Plane) (frequency u t)) (K.innerSupportFun u) := by
  obtain ⟨pos,e,_,panel,c,pc,eq⟩ := axis_profile body sym hu
  exact ⟨pos,c,_,pc,panel.interlaces (fun f => bad (FiniteHull.pull e f)),eq⟩

private theorem analytic_transform (body : Body (K : Set Plane)) :
    AnalyticOnNhd ℝ (fun p : Plane × ℝ =>
      (Fibre.laplace (K : Set Plane) (frequency p.1 p.2)).re) univ := by
  intro z _
  have x : AnalyticAt ℝ (fun s : Plane × ℝ => s.1) z := analyticAt_fst
  have y : AnalyticAt ℝ (fun s : Plane × ℝ => s.2) z := analyticAt_snd
  have v : AnalyticAt ℝ (fun s : Plane × ℝ => frequency s.1 s.2) z := by
    have p : AnalyticAt ℝ (fun s : Plane × ℝ => π*s.2) z := analyticAt_const.fun_mul y
    have m : AnalyticAt ℝ (fun s : Plane × ℝ => Complex.I * (↑(π*s.2) : ℂ)) z :=
      analyticAt_const.fun_mul ((Complex.ofRealCLM.analyticAt _).comp p)
    exact m.fun_smul ((Liu.axis.analyticAt _).comp x)
  exact (Complex.reCLM.analyticAt _).comp
    (((Liu.transform_entire body _ (mem_univ _)).restrictScalars (𝕜 := ℝ)).comp v)

/-- Positive roots on all nonzero directions, without assuming
smoothness of the body, its support function or its chord lengths. -/
theorem strict_law (body : Body (K : Set Plane)) (sym : -(K : Set Plane) = K)
    (bad : ¬ FiniteHull (K : Set Plane)) :
    ∃ L : RadialLaw K, ∀ n u, u ≠ 0 →
      BandRoot (fun t => Fibre.laplace (K : Set Plane) (frequency u t))
        (K.innerSupportFun u) n (L.r n u) := by
  obtain ⟨bands,br,roots⟩ := bands_of_chords
    (Z := fun u t => Fibre.laplace (K : Set Plane) (frequency u t))
    (isOpen_compl_singleton (x := (0:Plane))) (support_continuous K)
    (analytic_transform body) (fun _ hu => on_axis body sym bad hu)
  exact ⟨⟨bands,roots⟩,br⟩

theorem law_of_nonpolygon (body : Body (K : Set Plane)) (sym : -(K : Set Plane) = K)
    (bad : ¬ FiniteHull (K : Set Plane)) : Nonempty (RadialLaw K) := by
  obtain ⟨L,_⟩ := strict_law body sym bad
  exact ⟨L⟩

/-- An origin-symmetric plane body which is not a finite convex hull. -/
structure Nonpolygon (K : Figure) : Prop where
  body : Body (K : Set Plane)
  sym : -(K : Set Plane) = K
  infinite : ¬ FiniteHull (K : Set Plane)

theorem Nonpolygon.law (a : Nonpolygon K) : Nonempty (RadialLaw K) :=
  law_of_nonpolygon a.body a.sym a.infinite

end Matheron.Spectrum
