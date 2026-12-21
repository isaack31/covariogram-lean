import PlanarZeroSet
import BranchZeros
import SharedLines

/-! A boundary law sharing one zero per line with a nonpolygonal
planar body vanishes on an entire branch. The support function
enters only in the pointwise argument, before analytic continuation. -/
open Set MeasureTheory ConvexBody Matheron.Boundary Matheron.Liu Matheron.Mean
  Matheron.Spectrum Matheron.FourRays
open scoped Real RealInnerProductSpace Pointwise ComplexConjugate
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "U" => ({0}ᶜ : Set X)
variable {T : Figure}

def VanishesOn (L : RadialLaw T) (μ : Measure ↥(frontier (T : Set X))) (n : ℕ) :=
  ∀ u : X, u ≠ 0 → (∫ p : ↥(frontier (T : Set X)),
    Complex.exp (frequency u (L.r n u) p) ∂μ) = 0

private theorem select_band (L : RadialLaw T)
    (μ : Measure ↥(frontier (T : Set X))) [IsProbabilityMeasure μ]
    (cover : ∀ u ∈ U, ∃ n, (∫ p : ↥(frontier (T : Set X)),
      Complex.exp (frequency u (L.r n u) p) ∂μ) = 0) : ∃ n, VanishesOn L μ n := by
  let : CompactSpace ↥(frontier (T : Set X)) := isCompact_iff_compactSpace.mp
    (T.isCompact.of_isClosed_subset isClosed_frontier T.isCompact.isClosed.frontier_subset)
  let H (n : ℕ) (u : X) := ∫ p : ↥(frontier (T : Set X)),
    Complex.exp (frequency u (L.r n u) p) ∂μ
  have an (n : ℕ) : AnalyticOnNhd ℝ (H n) U := by
    intro u hu
    have a : AnalyticAt ℝ (fun v => π * L.r n v) u :=
      analyticAt_const.fun_mul (L.analytic n u hu)
    have b : AnalyticAt ℝ (fun v => Complex.I * (↑(π * L.r n v) : ℂ)) u :=
      analyticAt_const.fun_mul ((Complex.ofRealCLM.analyticAt _).comp a)
    exact ((law_entire μ _ (mem_univ _)).restrictScalars (𝕜 := ℝ)).comp
      (b.fun_smul (Liu.axis.analyticAt _))
  obtain ⟨n,e⟩ := one_branch (f := fun _ => (0 : ℂ)) isOpen_compl_singleton
    punctured_connected (fun _ _ => analyticAt_const) an
    (fun u hu => (cover u hu).imp fun _ h => h.symm)
  exact ⟨n,fun _ hu => (e hu).symm⟩

private theorem positive_sign {w : X} {z : ℂ} {t : ℝ}
    (μ : Measure ↥(frontier (T : Set X))) (side : z = imaginary t ∨ z = -imaginary t)
    (zero : (∫ p : ↥(frontier (T : Set X)), Complex.exp (z * (⟪w,(p : X)⟫ : ℂ)) ∂μ) = 0) :
    (∫ p : ↥(frontier (T : Set X)), Complex.exp (frequency w t p) ∂μ) = 0 := by
  rcases side with rfl|rfl
  · exact zero
  have h := congrArg (conj : ℂ → ℂ) zero
  rw [← integral_conj,map_zero] at h
  simp only [← Complex.exp_conj,map_mul,map_neg,imaginary,Complex.conj_I,
    Complex.conj_ofReal,neg_mul,neg_neg] at h
  exact h

theorem band_for_law (np : Nonpolygon T) (L : RadialLaw T)
    (br : ∀ n u, u ≠ 0 → BandRoot (fun t => Fibre.laplace (T : Set X) (frequency u t))
      (T.innerSupportFun u) n (L.r n u))
    (μ : Measure ↥(frontier (T : Set X))) [IsProbabilityMeasure μ]
    (zero : ∀ ξ : X →L[ℝ] ℝ, (∃ p ∈ (T : Set X), ∃ q ∈ (T : Set X), ξ p ≠ ξ q) →
      ∃ z : ℂ, (∫ y in (T : Set X), Complex.exp (z * ξ y)) = 0 ∧
        (∫ y : ↥(frontier (T : Set X)), Complex.exp (z * ξ y) ∂μ) = 0) :
    ∃ n, VanishesOn L μ n := by
  apply select_band L μ
  intro u hu
  let h := T.innerSupportFun u
  have pos : 0 < h := L.pos u hu
  let w := h⁻¹ • u
  have hw : T.innerSupportFun w = 1 := by
    unfold w
    rw [innerSupportFun_smul_of_nonneg _ _ (inv_nonneg.mpr pos.le)]
    exact inv_mul_cancel₀ pos.ne'
  obtain ⟨p,hp,e⟩ := T.exists_mem_inner_eq_innerSupportFun w
  have neg : -p ∈ (T : Set X) := by rw [← np.sym]; exact neg_mem_neg.mpr hp
  have sep : (innerSL ℝ w) p ≠ (innerSL ℝ w) (-p) := by
    change ⟪w,p⟫ ≠ ⟪w,-p⟫
    rw [inner_neg_right,real_inner_comm p w,e,hw]
    norm_num
  obtain ⟨z,area,bound⟩ := zero (innerSL ℝ w) ⟨p,hp,-p,neg,sep⟩
  have bounds : InBands (fun n => L.r n w) := by
    intro n
    simpa only [hw,mul_one,Set.mem_Ioo] using (br n w (unit_nonzero hw)).1
  obtain ⟨j,side⟩ := on_bands np.body np.sym L hw bounds (z := z) area
  have b := positive_sign (w := w) μ side bound
  have a := (L.roots w (unit_nonzero hw) _ (bounds.pos j)).mpr ⟨j,rfl⟩
  have scale : frequency w (L.r j w) = frequency u (L.r j w / h) := by
    ext1 x
    change imaginary _ * (⟪h⁻¹ • u,x⟫ : ℂ) = imaginary _ * (⟪u,x⟫ : ℂ)
    rw [real_inner_smul_left]
    simp only [imaginary,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv]
    ring
  rw [scale] at a
  obtain ⟨k,eq⟩ := (L.roots u hu _ (div_pos (bounds.pos j) pos)).mp a
  rw [scale,eq] at b
  exact ⟨k,b⟩

theorem common_band (np : Nonpolygon T) (L : RadialLaw T)
    (br : ∀ n u, u ≠ 0 → BandRoot (fun t => Fibre.laplace (T : Set X) (frequency u t))
      (T.innerSupportFun u) n (L.r n u))
    (lines : SharedLines (T : Set X) (T : Set X)) :
    ∃ μ : Measure ↥(frontier (T : Set X)), IsProbabilityMeasure μ ∧ ∃ n, VanishesOn L μ n := by
  obtain ⟨μ,prob,zero⟩ := lines
  exact ⟨μ,prob,band_for_law np L br μ zero⟩

end Matheron.DoubleTilt
