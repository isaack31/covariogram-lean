import ProfileCurve
import SupportChart
import FlatProfiles
import TransformCoordinates

/-! A centrally symmetric planar body other than a parallelogram has
an analytic first zero radius in every linear coordinate system. -/
open Set MeasureTheory Matheron.FourRays Matheron.Corner
open scoped Real Pointwise
noncomputable section
namespace Matheron.Boundary

private theorem scale_profile {p : ℝ → ℝ} (reg : RegularChord p) {c : ℝ} (hc : 0 < c) :
    RegularChord (fun x => c*p x) := by
  refine ⟨reg.concave.smul hc.le,fun _ hx _ hy le => mul_le_mul_of_nonneg_left
    (reg.decreasing hx hy le) hc.le,fun x hx => mul_nonneg hc.le (reg.nonneg x hx),?_,?_⟩
  · rintro ⟨k,e⟩
    exact reg.nonflat ⟨k/c,fun s hs => (eq_div_iff hc.ne').mpr (by rw [mul_comm]; exact e s hs)⟩
  · rintro ⟨k,e⟩
    refine reg.nontent ⟨k/c,fun s hs => ?_⟩
    apply mul_left_cancel₀ hc.ne'
    rw [e s hs,← mul_assoc,mul_div_cancel₀ _ hc.ne']

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Set E} {μ : E ≃L[ℝ] (ℝ × ℝ)}

theorem pull_hull (e : E ≃L[ℝ] (ℝ × ℝ)) (h : FourHull (e '' T)) : FourHull T := by
  obtain ⟨p,q,eq⟩ := h
  refine ⟨e.symm p,e.symm q,?_⟩
  have inv : e.symm '' (e '' T) = T := by simp [image_image]
  rw [← inv,eq]
  have lin := e.symm.toLinearEquiv.toLinearMap.image_convexHull {p,q,-p,-q}
  change e.symm '' convexHull ℝ {p,q,-p,-q} = convexHull ℝ (e.symm '' {p,q,-p,-q}) at lin
  rw [lin]
  simp only [image_insert_eq,image_singleton,map_neg]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem area_chart (body : Body T) (e : E ≃L[ℝ] (ℝ × ℝ))
    {t h : ℝ} (axis : ∀ p, (e p).1 = (Real.cos t*(μ p).1 + Real.sin t*(μ p).2)/h) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, areaRay T μ (rayDir t) (z/h) =
      (c:ℂ) * ∫ p in e '' T, Complex.exp (↑(z*p.1)*Complex.I) := by
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨c,pos,lin⟩ := Fibre.linear_laplace_pos e
  refine ⟨c,pos,fun z => ?_⟩
  let f : (ℝ × ℝ) →L[ℝ] ℂ :=
    ((z:ℂ)*Complex.I) • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have apply (p : ℝ × ℝ) : f p = ↑(z*p.1)*Complex.I := by
    change (z:ℂ) * Complex.I * (p.1:ℂ) = _
    rw [Complex.ofReal_mul]
    ring
  have eq : areaRay T μ (rayDir t) (z/h) =
      exponentialTransform T (f.comp e.toContinuousLinearMap) := by
    unfold areaRay exponentialTransform
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    change Complex.exp (↑(z/h*(Real.cos t*(μ p).1+Real.sin t*(μ p).2))*Complex.I) =
      Complex.exp (f (e p))
    rw [apply,axis,div_mul_eq_mul_div₀,mul_div_assoc]
  rw [eq,lin body.compact]
  unfold Fibre.laplace
  simp_rw [apply]

private theorem chart_transform (body : Body T) (e : E ≃L[ℝ] (ℝ × ℝ))
    {t h : ℝ} (axis : ∀ p, (e p).1 = (Real.cos t*(μ p).1 + Real.sin t*(μ p).2)/h)
    (panel : Panel (e '' T)) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, areaRay T μ (rayDir t) (z/h) =
      ↑(profileRay (fun x => c*width (e '' T) x) z) := by
  obtain ⟨c,pos,eq⟩ := area_chart body e axis
  refine ⟨c,pos,fun z => ?_⟩
  rw [eq]
  rw [panel.transform,← Complex.ofReal_mul]
  unfold profileRay
  rw [mul_left_comm,← integral_const_mul]
  congr 2
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => mul_left_comm _ _ _)

theorem supported_profiles (body : Body T) (sym : -T = T) (bad : ¬ FourHull T)
    (μ : E ≃L[ℝ] (ℝ × ℝ)) :
    ∃ h : ℝ → ℝ, Continuous h ∧ ∀ t,
      IsGreatest ((fun p => Real.cos t*(μ p).1 + Real.sin t*(μ p).2) '' T) (h t) ∧
      HasProfile (areaRay T μ (rayDir t)) (h t) := by
  obtain ⟨h,cont,charts⟩ := support_charts body sym μ
  refine ⟨h,cont,fun t => ?_⟩
  obtain ⟨pos,att,e,axis,proj⟩ := charts t
  refine ⟨att,?_⟩
  have panel : Panel (e '' T) := by
    refine ⟨body.compact.image e.continuous,body.convex.linear_image e.toLinearEquiv.toLinearMap,?_,proj⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,by rw [← sym]; exact neg_mem_neg.mpr hx,map_neg e x⟩
  obtain ⟨c,pc,eq⟩ := chart_transform body e axis panel
  exact ⟨pos,_,scale_profile (panel.regular (fun h => bad (pull_hull e h))) pc,eq⟩

theorem planar_profiles (body : Body T) (sym : -T = T) (bad : ¬ FourHull T)
    (μ : E ≃L[ℝ] (ℝ × ℝ)) : SectionProfiles T μ := by
  obtain ⟨h,cont,data⟩ := supported_profiles body sym bad μ
  exact ⟨h,cont,fun t => (data t).2⟩

theorem first_analytic (body : Body T) (sym : -T = T) (bad : ¬ FourHull T)
    (μ : E ≃L[ℝ] (ℝ × ℝ)) : AnalyticOnNhd ℝ (firstZero T μ ∘ rayDir) univ :=
  (planar_profiles body sym bad μ).analytic body

/-- Only the contact positions and the four frequency bounds are extra
inputs to this form of the boundary theorem. -/
theorem finite_first_directions (body : Body T) (sym : -T = T) (bad : ¬ FourHull T)
    {β γ : ℝ} (test : FourDirections T μ (firstZero T μ ∘ rayDir) β γ)
    (σ : Measure ↥(frontier T)) [IsProbabilityMeasure σ] :
    {v : ℝ × ℝ | v.1^2+v.2^2 = 1 ∧
      (∫ p : ↥(frontier T), wave μ (firstZero T μ) v p ∂σ) = 0}.Finite :=
  (planar_profiles body sym bad μ).finite body test σ

end Matheron.Boundary
