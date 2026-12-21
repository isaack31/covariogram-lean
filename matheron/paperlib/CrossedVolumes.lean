import PairedWindows
import OppositeFibres

/-! A real tilt at each of the four contacts gives the product needed
to identify the opposite volumes from a single family of vertical limits. -/
open Set MeasureTheory Filter Matheron.Boundary
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
open Liu
local notation "X" => EuclideanSpace ℝ (Fin 6)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "V" => (X →L[ℝ] ℂ)
local notation "Frame" => (X ≃L[ℝ] (Plane × Y))
variable {K L : Set X} {D : Set Plane} {hd : Body D} {n : Plane} {e : Frame}
    {δ M : ℝ} {A : SideChart D n δ M} {B : SideChart D (-n) δ M}

theorem RealContact.peak (c : RealContact K e D hd n) (S : SideChart D n δ M) :
    Body (sec4 (e '' K) S.chart.p) ∧ ∀ w : Y →L[ℝ] ℂ,
      Tendsto (fun t => Fibre.laplace (e '' K) (jointAxis n w t) /
        (Matheron.laplace D (t • n) : ℂ)) atTop (𝓝 (Fibre.laplace (sec4 (e '' K) S.chart.p) w)) := by
  obtain ⟨body,proj,p,pos,face,avg⟩ := c
  have eq : S.chart.p = p := face _ S.pole
    (sub_eq_zero.mp ((S.depth S.chart.p).symm.trans (by simp [ArcChart.depth]))).symm
  subst p
  subst D
  exact ⟨fibre_body e body pos,transform_at_peak (body.compact.image e.continuous) hd face avg⟩

theorem contact_product (eq : covariogram K = covariogram L)
    (ka : RealContact K e D hd n) (kb : RealContact K e D hd (-n))
    (la : RealContact L e D hd n) (lb : RealContact L e D hd (-n))
    (A : SideChart D n δ M) (B : SideChart D (-n) δ M) (ξ : Y) :
    sectionFourier (sec4 (e '' K) A.chart.p) ξ * sectionFourier (sec4 (e '' K) B.chart.p) (-ξ) =
      sectionFourier (sec4 (e '' L) A.chart.p) ξ * sectionFourier (sec4 (e '' L) B.chart.p) (-ξ) := by
  let : (volume : Measure (Plane × Y)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have pair : ∀ w, Fibre.pair (e '' K) w = Fibre.pair (e '' L) w := by
    have q := (Fibre.affine_iff ka.body la.body e.toLinearEquiv 0 0).mp eq
    change ∀ w, Fibre.pair ((fun x => e x - 0) '' K) w =
      Fibre.pair ((fun x => e x - 0) '' L) w at q
    simpa only [sub_zero] using q
  let w := point ξ 0
  have left := ((ka.peak A).2 w).mul ((kb.peak B).2 (-w))
  have right := ((la.peak A).2 w).mul ((lb.peak B).2 (-w))
  unfold sectionFourier
  rw [show point (-ξ) (0:Y) = -w by simpa [w] using point_reflect ξ 0]
  refine tendsto_nhds_unique_of_eventuallyEq left right (Eventually.of_forall fun t => ?_)
  have neg : jointAxis (-n) (-w) t = -jointAxis n w t := by
    apply ContinuousLinearMap.ext
    intro z
    change (⟪t • (-n),z.1⟫ : ℂ) + -w z.2 = -((⟪t • n,z.1⟫ : ℂ) + w z.2)
    rw [smul_neg,inner_neg_left,Complex.ofReal_neg,neg_add]
  dsimp only [Pi.mul_apply]
  rw [neg,div_mul_div_comm,div_mul_div_comm,← Fibre.pair,← Fibre.pair,pair]

private theorem balance_of_front (eq : covariogram K = covariogram L)
    (ka : RealContact K e D hd n) (kb : RealContact K e D hd (-n))
    (la : RealContact L e D hd n) (lb : RealContact L e D hd (-n))
    (front : fibreVolume (e '' K) A.chart.p = fibreVolume (e '' L) B.chart.p) :
    FourContacts K L e hd A B := by
  refine ⟨ka,kb,la,lb,front,?_⟩
  have prod := contact_product eq ka kb la lb A B
  have mass := prod 0
  unfold fibreVolume at front
  rw [neg_zero,section_zero,section_zero,section_zero,section_zero,← front,mul_comm _ (↑(volume.real
    (sec4 (e '' K) A.chart.p)) : ℂ)] at mass
  exact Complex.ofReal_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
    (vol_pos (ka.peak A).1).ne') mass)

/-- The factor, its recurring zeros and the vertical limits are explicit.
No alignment, shifted Fourier samples or equalities of volumes are supplied. -/
theorem FourContacts.of_vertical (eq : covariogram K = covariogram L)
    (ka : RealContact K e D hd n) (kb : RealContact K e D hd (-n))
    (la : RealContact L e D hd n) (lb : RealContact L e D hd (-n))
    {ρ a b : ℂ} {F : CapFrame X} {N : NormalSweep K Y ρ} {f g : V → ℂ}
    (fact : Factorization K L f g) (zero : ∃ᶠ j in atTop, g (F.seed j) = 0) (ha : a ≠ 0)
    (limits : ∀ᶠ ξ in 𝓝 (0:Y), VerticalLimits F N L
      (sec4 (e '' K) A.chart.p) (sec4 (e '' K) B.chart.p)
      (sec4 (e '' L) A.chart.p) (sec4 (e '' L) B.chart.p) a b ξ) :
    FourContacts K L e hd A B ∧ ‖a‖ = ‖b‖ ∧
      covariogram (sec4 (e '' K) A.chart.p) = covariogram (sec4 (e '' L) B.chart.p) := by
  have prod := contact_product eq ka kb la lb A B
  obtain ⟨norm,front,cov⟩ := vertical_spectrum_of_product
    (ka.peak A).1 (kb.peak B).1 (lb.peak B).1 ha
    (limits.mono fun _ h => CapLimits.endRows h ka.body la.body fact zero) prod
  exact ⟨balance_of_front eq ka kb la lb front,norm,cov⟩

/-- Only the factorization is shared between the vertical segments.
Each segment may select its own convergent subsequence of zeros. -/
theorem FourContacts.by_segments (eq : covariogram K = covariogram L)
    (ka : RealContact K e D hd n) (kb : RealContact K e D hd (-n))
    (la : RealContact L e D hd n) (lb : RealContact L e D hd (-n))
    {f g : V → ℂ} (fact : Factorization K L f g)
    (limits : ∀ᶠ ξ in 𝓝 (0:Y), ∃ (ρ a b : ℂ) (F : CapFrame X) (N : NormalSweep K Y ρ),
      (∃ᶠ j in atTop, g (F.seed j) = 0) ∧ a ≠ 0 ∧ VerticalLimits F N L
        (sec4 (e '' K) A.chart.p) (sec4 (e '' K) B.chart.p)
        (sec4 (e '' L) A.chart.p) (sec4 (e '' L) B.chart.p) a b ξ) :
    FourContacts K L e hd A B := by
  have prod := contact_product eq ka kb la lb A B
  apply balance_of_front eq ka kb la lb
  refine (vertical_spectrum_by_segments (ka.peak A).1 (kb.peak B).1 (lb.peak B).1 ?_ prod).1
  filter_upwards [limits] with ξ h
  obtain ⟨ρ,a,b,F,N,zero,ha,lim⟩ := h
  exact ⟨ρ,a,b,ha,CapLimits.endRows lim ka.body la.body fact zero⟩

end Matheron.Contact
