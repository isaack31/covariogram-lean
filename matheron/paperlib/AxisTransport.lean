import PlanarRadius

/-! The contact chart is used to prove finiteness. The conclusion
holds in any linear chart, with the radial frequency rescaled. -/
open Set MeasureTheory Matheron.FourRays
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Set E} {μ ν : E ≃L[ℝ] (ℝ × ℝ)}

private def proj (μ : E ≃L[ℝ] (ℝ × ℝ)) (v : ℝ × ℝ) (p : E) :=
  v.1*(μ p).1 + v.2*(μ p).2

private def coeff (μ ν : E ≃L[ℝ] (ℝ × ℝ)) (v : ℝ × ℝ) :=
  (proj μ v (ν.symm (1,0)),proj μ v (ν.symm (0,1)))

private def unit (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1/Real.sqrt (z.1^2+z.2^2),z.2/Real.sqrt (z.1^2+z.2^2))

private theorem coeff_eq (μ ν : E ≃L[ℝ] (ℝ × ℝ)) (v : ℝ × ℝ) (p : E) :
    proj ν (coeff μ ν v) p = proj μ v p := by
  have eq : ν p = (ν p).1 • ((1,0):ℝ × ℝ) + (ν p).2 • ((0,1):ℝ × ℝ) := by
    ext <;> simp
  have image := congrArg (fun z => μ (ν.symm z)) eq
  simp only [ContinuousLinearEquiv.symm_apply_apply,map_add,map_smul] at image
  unfold coeff proj
  rw [image]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

private theorem normalize (μ ν : E ≃L[ℝ] (ℝ × ℝ))
    {v : ℝ × ℝ} (hv : v.1^2+v.2^2 = 1) :
    ∃ (u : ℝ × ℝ) (m : ℝ), 0 < m ∧ u.1^2+u.2^2 = 1 ∧
      (∀ p, proj ν v p = m * proj μ u p) ∧ unit (coeff μ ν u) = v := by
  let w := coeff ν μ v
  let m := Real.sqrt (w.1^2+w.2^2)
  have sq : m^2 = w.1^2+w.2^2 := Real.sq_sqrt (by positivity)
  have pos : 0 < m := by
    apply Real.sqrt_pos.mpr
    by_contra! h
    have e : w.1 = 0 := by nlinarith only [h,sq_nonneg w.2]
    have f : w.2 = 0 := by nlinarith only [h,sq_nonneg w.1]
    have z := coeff_eq ν μ v (ν.symm v)
    change proj μ w _ = _ at z
    simp [proj,e,f] at z
    nlinarith only [z,hv]
  let u := unit w
  have relation (p : E) : proj ν v p = m * proj μ u p := by
    rw [← coeff_eq ν μ v]
    change w.1*(μ p).1 + w.2*(μ p).2 = m*((w.1/m)*(μ p).1 + (w.2/m)*(μ p).2)
    field_simp
  refine ⟨u,m,pos,?_,relation,?_⟩
  · change (w.1/m)^2+(w.2/m)^2 = 1
    rw [div_pow,div_pow,← add_div,← sq,div_self (pow_ne_zero _ pos.ne')]
  · have x := relation (ν.symm (1,0))
    have y := relation (ν.symm (0,1))
    have x' : v.1 = m*(coeff μ ν u).1 := by simpa [proj,coeff] using x
    have y' : v.2 = m*(coeff μ ν u).2 := by simpa [proj,coeff] using y
    have norm : Real.sqrt ((coeff μ ν u).1^2+(coeff μ ν u).2^2) = 1/m := by
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      rw [x',y',mul_pow,mul_pow,← mul_add] at hv
      field_simp
      linarith only [hv]
    unfold unit
    rw [norm]
    apply Prod.ext
    · change (coeff μ ν u).1 / (1/m) = v.1
      rw [one_div,div_inv_eq_mul,mul_comm]; exact x'.symm
    · change (coeff μ ν u).2 / (1/m) = v.2
      rw [one_div,div_inv_eq_mul,mul_comm]; exact y'.symm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem first_least (hp : SectionProfiles T μ) {u : ℝ × ℝ} (hu : u.1^2+u.2^2 = 1) :
    IsLeast {s | 0 < s ∧ areaRay T μ u s = 0} (firstZero T μ u) := by
  obtain ⟨t,_,rfl⟩ := dir_angle u hu
  obtain ⟨h,_,profiles⟩ := hp
  have pos := (profiles t).1
  obtain ⟨⟨inside,_,_,uniq⟩,zero⟩ := (profiles t).first
  refine ⟨⟨pos_of_mul_pos_left (Real.pi_pos.trans inside.1) pos.le,zero⟩,?_⟩
  rintro v ⟨pv,hv⟩
  by_contra! small
  exact small.ne (uniq v ⟨mul_pos pv pos,(mul_lt_mul_of_pos_right small pos).trans inside.2⟩
    (congrArg Complex.re hv))

private theorem rescale_first {A B : ℝ → ℂ} {m x y : ℝ} (pos : 0 < m)
    (area : ∀ s, B s = A (s*m))
    (a : IsLeast {s | 0 < s ∧ A s = 0} x)
    (b : IsLeast {s | 0 < s ∧ B s = 0} y) : x = y*m := by
  apply le_antisymm
  · exact a.2 (show y*m ∈ {s | 0 < s ∧ A s = 0} from ⟨mul_pos b.1.1 pos,(area y).symm.trans b.1.2⟩)
  · apply (le_div_iff₀ pos).mp
    exact b.2 ⟨div_pos a.1.1 pos,by rw [area,div_mul_cancel₀ _ pos.ne']; exact a.1.2⟩

private theorem wave_change (body : Body T) (sym : -T = T) (bad : ¬ FourHull T)
    {u v : ℝ × ℝ} {m : ℝ} (pos : 0 < m) (hu : u.1^2+u.2^2 = 1) (hv : v.1^2+v.2^2 = 1)
    (rel : ∀ p, proj ν v p = m * proj μ u p) :
    wave μ (firstZero T μ) u = wave ν (firstZero T ν) v := by
  have eqWave (s : ℝ) :
      wave ν (fun _ => s) v = wave μ (fun _ => s*m) u := by
    funext p
    have eq : v.1*(ν p).1+v.2*(ν p).2 = m*(u.1*(μ p).1+u.2*(μ p).2) := rel p
    simp only [wave,eq,mul_assoc]
  have area (s : ℝ) : areaRay T ν v s = areaRay T μ u (s*m) := by
    unfold areaRay
    rw [eqWave]
  have a := first_least (planar_profiles body sym bad μ) hu
  have b := first_least (planar_profiles body sym bad ν) hv
  have scale := rescale_first pos area a b
  funext p
  have eq : v.1*(ν p).1+v.2*(ν p).2 = m*(u.1*(μ p).1+u.2*(μ p).2) := rel p
  simp only [wave,eq,scale,mul_assoc]

theorem finite_in_any_chart (body : Body T) (sym : -T = T) (bad : ¬ FourHull T)
    {β γ : ℝ} (test : FourDirections T μ (firstZero T μ ∘ rayDir) β γ)
    (ν : E ≃L[ℝ] (ℝ × ℝ)) (σ : Measure ↥(frontier T)) [IsProbabilityMeasure σ] :
    {v : ℝ × ℝ | v.1^2+v.2^2 = 1 ∧
      (∫ p : ↥(frontier T), wave ν (firstZero T ν) v p ∂σ) = 0}.Finite := by
  apply ((finite_first_directions body sym bad test σ).image (fun u => unit (coeff μ ν u))).subset
  rintro v ⟨hv,zero⟩
  obtain ⟨u,m,pos,hu,rel,back⟩ := normalize μ ν hv
  refine ⟨u,⟨hu,?_⟩,back⟩
  rw [wave_change body sym bad pos hu hv rel]
  exact zero

end Matheron.Boundary
