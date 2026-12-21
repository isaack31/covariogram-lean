import MinimumContacts
import RowGrowth

/-! Transfer the first polynomial row to the actual section. The affine
shift and the Jacobian enter only in the entire complementary factor.
Both signed tilts use this same row. -/
open Set MeasureTheory Filter Polynomial Matheron.Contact Matheron.Liu
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X₂ × X₄))
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {J : Set (X₂ × Y)} {u : X₂} {ℓ : Y →L[ℝ] ℂ}
    {K L : Set E} {f g : V → ℂ} {i w : V} {p q : E} {n l : ℕ}

private def joint (u : X₂) (ℓ : Y →L[ℝ] ℂ) (t : ℝ) (z : ℂ) : (X₂ × Y) →L[ℝ] ℂ :=
  (Liu.axis (t • u)).comp (ContinuousLinearMap.fst ℝ X₂ Y) +
    (z • ℓ).comp (ContinuousLinearMap.snd ℝ X₂ Y)

theorem phase_joint (J : Set (X₂ × Y)) (u : X₂) (ℓ : Y →L[ℝ] ℂ) (t : ℝ) (z : ℂ) :
    phaseMean J u 0 (z • ℓ) t = (laplace (Prod.fst '' J) (t • u) : ℂ)⁻¹ *
      Fibre.laplace J (joint u ℓ t z) := by
  rw [phaseMean,Complex.real_smul,Complex.ofReal_inv,Fibre.laplace]
  congr 1
  apply integral_congr_ae
  filter_upwards with a
  change Real.exp ⟪t • u,a.1⟫ • Complex.exp ((z • ℓ) (a.2+0)) =
    Complex.exp ((⟪t • u,a.1⟫:ℂ) + (z • ℓ) a.2)
  rw [Complex.real_smul,Complex.ofReal_exp,add_zero,Complex.exp_add]

/-- The normalized transform of the affine chart at the first contact. -/
def fibreRatio (K : Set E) (e : Frame) (x : X₂) (v : V) :=
  fibreIntegral (e '' K) (fibreWeight e v) x / (volume.real (sec4 (e '' K) x) : ℂ)

theorem fibre_phase_scale (e : Frame) (x : X₂) (hK : Body K)
    (b : X₄ ≃L[ℝ] (X₂ × Y)) (r : X₂ × Y)
    (image : J = (fun y => b y - r) '' sec4 (e '' K) x)
    (hi : ∀ y, i (e.symm (0,y)) = (⟪u,(b y).1⟫:ℂ))
    (hw : ∀ y, w (e.symm (0,y)) = ℓ (b y).2)
    (pos : 0 < volume.real (sec4 (e '' K) x)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (t : ℝ) (z : ℂ), phaseMean J u 0 (z • ℓ) t =
      (laplace (Prod.fst '' J) (t • u) : ℂ)⁻¹ * c *
      Complex.exp (-((t:ℂ)*(i (e.symm (x,0)) + (⟪u,r.1⟫:ℂ)) +
        z*(w (e.symm (x,0)) + ℓ r.2))) * fibreRatio K e x ((t:ℂ) • i + z • w) := by
  let : (volume : Measure (X₂ × Y)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let S := sec4 (e '' K) x
  have k : IsCompact S := sec4_compact (hK.compact.image e.continuous) x
  obtain ⟨c,nz,lin⟩ := Fibre.linear_laplace b
  let v (t : ℝ) (z : ℂ) := (t:ℂ) • i + z • w
  have nv : (volume.real S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pos.ne'
  refine ⟨(volume.real S : ℂ) / c,div_ne_zero nv nz,fun t z => ?_⟩
  have link (y : X₄) : v t z (e.symm (0,y)) = joint u ℓ t z (b y) := by
    change (t:ℂ) * i (e.symm (0,y)) + z * w (e.symm (0,y)) =
      (⟪t • u,(b y).1⟫:ℂ) + z * ℓ (b y).2
    rw [hi,hw,real_inner_smul_left,Complex.ofReal_mul]
  have I : fibreIntegral (e '' K) (fibreWeight e (v t z)) x =
      Complex.exp (v t z (e.symm (x,0))) * (c * Fibre.laplace (b '' S) (joint u ℓ t z)) := by
    rw [weight_sep]
    apply congrArg (fun d => Complex.exp (v t z (e.symm (x,0))) * d)
    refine Eq.trans ?_ (lin k (joint u ℓ t z))
    unfold exponentialTransform
    apply integral_congr_ae
    filter_upwards with y
    exact congrArg Complex.exp (link y)
  have im : J = (fun y => y-r) '' (b '' S) := by rw [image_image]; exact image
  have sh : Fibre.laplace J (joint u ℓ t z) = Complex.exp (-(joint u ℓ t z r)) *
      Fibre.laplace (b '' S) (joint u ℓ t z) := by
    rw [im,Fibre.translate_laplace (k.image b.continuous)]
  have h : Complex.exp (-((t:ℂ)*(i (e.symm (x,0)) + (⟪u,r.1⟫:ℂ)) +
      z*(w (e.symm (x,0)) + ℓ r.2))) * Complex.exp (v t z (e.symm (x,0))) =
      Complex.exp (-(joint u ℓ t z r)) := by
    rw [← Complex.exp_add]
    congr 1
    change _ + ((t:ℂ)*i (e.symm (x,0)) + z*w (e.symm (x,0))) =
      -((⟪t • u,r.1⟫:ℂ) + z*ℓ r.2)
    rw [real_inner_smul_left,Complex.ofReal_mul]
    ring
  rw [phase_joint,sh,← h]
  change _ = _ * (fibreIntegral (e '' K) (fibreWeight e (v t z)) x / (volume.real S : ℂ))
  rw [I]
  field_simp

/-- Affine fibre coordinates. The two dual identities are needed only on
the kernel of the first projection. -/
theorem fibre_phase_row (e : Frame) (x : X₂) (hK : Body K)
    (b : X₄ ≃L[ℝ] (X₂ × Y)) (r : X₂ × Y)
    (image : J = (fun y => b y - r) '' sec4 (e '' K) x)
    (hi : ∀ y, i (e.symm (0,y)) = (⟪u,(b y).1⟫:ℂ))
    (hw : ∀ y, w (e.symm (0,y)) = ℓ (b y).2)
    (pos : 0 < volume.real (sec4 (e '' K) x))
    (ag : AnalyticOnNhd ℂ g univ) {j : V} {P : ℂ → ℂ[X]}
    (row : ∀ s z : ℂ, let v := s • i + z • w
      fibreIntegral (e '' K) (fibreWeight e v) x / (volume.real (sec4 (e '' K) x) : ℂ) *
        Complex.exp (-(v (p+q))) = reversedJet (recentered g q) j l 0 v * (P z).eval s) :
    ∃ B : ℝ → ℂ → ℂ, (∀ t, Differentiable ℂ (B t)) ∧
      ∀ t z, phaseMean J u 0 (z • ℓ) t = (P z).eval (t:ℂ) * B t z := by
  obtain ⟨c,_,scale⟩ := fibre_phase_scale e x hK b r image hi hw pos
  let v (t : ℝ) (z : ℂ) := (t:ℂ) • i + z • w
  let a := i (e.symm (x,0)) + (⟪u,r.1⟫:ℂ)
  let h := w (e.symm (x,0)) + ℓ r.2
  let B (t : ℝ) (z : ℂ) := (laplace (Prod.fst '' J) (t • u) : ℂ)⁻¹ * c *
    Complex.exp (-((t:ℂ)*a+z*h)) * Complex.exp (v t z (p+q)) *
      reversedJet (recentered g q) j l 0 (v t z)
  refine ⟨B,fun t => ?_,fun t z => ?_⟩
  · have dg : Differentiable ℂ (lineJet (recentered g q) l j) :=
      fun z => (analytic_lineJet (analytic_recentered ag q) l j z (mem_univ _)).differentiableAt
    have e₂ (z : ℂ) : v t z (p+q) = (t:ℂ) * i (p+q) + z * w (p+q) := rfl
    unfold B
    simp_rw [reversedJet_zero,e₂]
    unfold v
    fun_prop
  · have R : fibreRatio K e x (v t z) * Complex.exp (-(v t z (p+q))) =
        reversedJet (recentered g q) j l 0 (v t z) * (P z).eval (t:ℂ) := row _ _
    rw [Complex.exp_neg,← div_eq_mul_inv,div_eq_iff (Complex.exp_ne_zero _)] at R
    rw [scale]
    unfold B
    change _ * fibreRatio K e x (v t z) = _
    rw [R]
    unfold a h
    ring

end Matheron.Boundary
