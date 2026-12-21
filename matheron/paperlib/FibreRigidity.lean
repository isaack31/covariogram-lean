import FibreAverage
import FibreRows

/-! A constraint on the selected factors at a four-dimensional section.
The two signed second tilts and the order of the coefficient are
consequences of a common first limit and the section geometry. -/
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

variable {T : Set Y} {a s d : Y}

/-- A line without first-order cancellation forces exponential dependence
of the leading coefficient. The template can have arbitrary shape. -/
theorem rigid_fibre_of_no_cancellation (hK : Body K) (fact : Factorization K L f g)
    (e : Frame) (m x : X₂) (pos : 0 < volume.real (sec4 (e '' K) x))
    (lim : ∀ u : V, Tendsto (fun t => shiftedTilt K (baseAxis e m) t u) atTop
      (𝓝 (fibreIntegral (e '' K) (fibreWeight e u) x / (volume.real (sec4 (e '' K) x) : ℂ))))
    (af : Along (recentered f p) i n) (ag : Along (recentered g q) (baseAxis e m) l)
    (nz : lineJet (recentered g q) l (baseAxis e m) 0 ≠ 0)
    (b : X₄ ≃L[ℝ] (X₂ × Y)) (r : X₂ × Y)
    (image : J = (fun y => b y - r) '' sec4 (e '' K) x)
    (hi : ∀ y, i (e.symm (0,y)) = (⟪u,(b y).1⟫:ℂ))
    (hw : ∀ y, w (e.symm (0,y)) = ℓ (b y).2)
    (base : Body (Prod.fst '' J)) (k : IsCompact J)
    (kt : IsCompact T) (all : fits J T)
    (plus : tightFace J T u s) (minus : tightFace J T (-u) d)
    (clear : ∀ z : ℂ, ¬ phaseCancels J u s d (z • ℓ)) :
    ∃ (P : ℂ → ℂ[X]) (c : ℂ), (P 0).natDegree ≤ n ∧
      (∀ j, Differentiable ℂ (fun z => (P z).coeff j)) ∧
      (∀ z, P z ≠ 0 ∧ (P z).natDegree = (P 0).natDegree ∧
        (P z).leadingCoeff = (P 0).leadingCoeff * Complex.exp (c*z)) ∧
      ∀ t z : ℂ, let η := t • i + z • w
        fibreIntegral (e '' K) (fibreWeight e η) x / (volume.real (sec4 (e '' K) x) : ℂ) *
          Complex.exp (-(η (p+q))) =
            reversedJet (recentered g q) (baseAxis e m) l 0 η * (P z).eval t := by
  have real := baseAxis_real e m
  obtain ⟨P,deg,coef,row⟩ := fact.first_rows hK real af ag nz w lim
  have h0 : P 0 ≠ 0 := by
    intro bad
    have z (u : V) : (0 : ℂ) • u = 0 := by ext1 x; exact zero_mul _
    have nv := Complex.ofReal_ne_zero.mpr pos.ne'
    have h := row 0 0
    simp [z,bad] at h
    have unit : fibreIntegral (e '' K) (fibreWeight e 0) x =
        (volume.real (sec4 (e '' K) x) : ℂ) := by
      simp [fibreIntegral,fibreWeight,Complex.real_smul]
    rw [unit] at h
    exact h.elim nv pos.ne'
  obtain ⟨B,ab,eB⟩ := fibre_phase_row e x hK b r image hi hw pos fact.analyticB row
  have same := degree_of_no_cancellation base k kt all plus minus clear deg coef h0 ab eB
  have live (z) : (P z).coeff (P 0).natDegree ≠ 0 := by
    rw [← (same z).2,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (same z).1
  obtain ⟨c,ec⟩ := fact.row_exponential (p := p) hK real nz lim deg coef i w row live
  refine ⟨P,c,deg 0,coef,fun z => ⟨(same z).1,(same z).2,?_⟩,row⟩
  rw [← coeff_natDegree, (same z).2,ec,coeff_natDegree]

/-- The true leading coefficient on a transverse line is a nonzero
constant times one exponential. The degree bound on the initial factor
does not have to be sharp. -/
theorem transverse_fibre_rigidity (hK : Body K) (fact : Factorization K L f g)
    (e : Frame) (m x : X₂) (pos : 0 < volume.real (sec4 (e '' K) x))
    (lim : ∀ u : V, Tendsto (fun t => shiftedTilt K (baseAxis e m) t u) atTop
      (𝓝 (fibreIntegral (e '' K) (fibreWeight e u) x / (volume.real (sec4 (e '' K) x) : ℂ))))
    (af : Along (recentered f p) i n) (ag : Along (recentered g q) (baseAxis e m) l)
    (nz : lineJet (recentered g q) l (baseAxis e m) 0 ≠ 0)
    (b : X₄ ≃L[ℝ] (X₂ × Y)) (r : X₂ × Y)
    (image : sweep J (0,a) 1 = (fun y => b y - r) '' sec4 (e '' K) x)
    (hi : ∀ y, i (e.symm (0,y)) = (⟪u,(b y).1⟫:ℂ))
    (hw : ∀ y, w (e.symm (0,y)) = ℓ (b y).2)
    (base : Body (Prod.fst '' J)) (k : IsCompact J) (v : Convex ℝ J)
    (dim : Module.finrank ℝ Y = 2)
    {y : X₂} (hy : y ∈ Prod.fst '' J) (full : (interior (sliceAt J y)).Nonempty)
    (kt : IsCompact T) (vt : Convex ℝ T) (o : 0 ∈ T) (two : T.Nontrivial)
    (area : 0 < volume.real (sweep T a 1)) (axis : ∀ z ∈ T, ℓ z = 0) (all : fits J T)
    (plus : tightFace J T u s) (minus : tightFace J T (-u) d) :
    ∃ (P : ℂ → ℂ[X]) (c : ℂ), (P 0).natDegree ≤ n ∧
      (∀ j, Differentiable ℂ (fun z => (P z).coeff j)) ∧
      (∀ z, P z ≠ 0 ∧ (P z).natDegree = (P 0).natDegree ∧
        (P z).leadingCoeff = (P 0).leadingCoeff * Complex.exp (c*z)) ∧
      ∀ t z : ℂ, let η := t • i + z • w
        fibreIntegral (e '' K) (fibreWeight e η) x / (volume.real (sec4 (e '' K) x) : ℂ) *
          Complex.exp (-(η (p+q))) =
            reversedJet (recentered g q) (baseAxis e m) l 0 η * (P z).eval t := by
  have dom : Body (Prod.fst '' sweep J (0,a) 1) := by rwa [sweep_base]
  refine rigid_fibre_of_no_cancellation hK fact e m x pos lim af ag nz b r image hi hw
    dom (sweep_compact k _ _) (sweep_compact kt _ _) (all.swept a) (plus.swept a)
    (minus.swept a) ?_
  exact fun z => no_transverse_cancellation base k v dim hy full kt vt o two area all plus minus
    (w := z • ℓ) (fun x hx => by simp [axis x hx])

end Matheron.Boundary
