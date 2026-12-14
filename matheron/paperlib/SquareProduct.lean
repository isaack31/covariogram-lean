import ModeProduct
import SquareTiles
import SquareCoefficients
import ScaleRange

open Set Filter Module MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron
open Fibre
namespace Fibre.Modes

private theorem opposite (P : Profile) : P.opp.opp = P := by
  cases P
  simp [Profile.opp]

private theorem laplace_neg {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
    [(volume : Measure X).IsAddHaarMeasure] {K : Set X} (k : IsCompact K) (v : X →L[ℝ] ℂ) :
    laplace K (-v) = laplace (-K) v := by
  rw [laplace,laplace,← integral_indicator k.measurableSet,← integral_indicator k.neg.measurableSet,
    ← integral_neg_eq_self (K.indicator _) volume]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : -p ∈ K <;> simp [hp]

/-- Geometric data in a common coordinate system. The two planar bases
vary independently. C may be a point, a segment or a full planar body. -/
structure SquareData (K L : Set Chart) (A B : Set (Base × ℝ)) where
  P : Profile
  Q : Profile
  C : Set Base
  k : IsCompact C
  v : Convex ℝ C
  n : C.Nonempty
  sym : -C = C
  first : ∃ h : ℝ, 0 ≤ h ∧ P.Intervals A h
  second : ∃ h : ℝ, 0 ≤ h ∧ Q.Intervals B h
  sum : Tiles P Q C K
  diff : Tiles P Q.opp C L

private theorem cont_minors {f g : Test → Triple} (a : Continuous f) (b : Continuous g) :
    Continuous (fun x => minors (f x) (g x)) := by
  unfold minors
  fun_prop

private theorem cont_scale {f : Test → Triple} (a : Continuous f) (p : Triple) :
    Continuous (fun x => scale p (f x)) := by
  unfold scale
  fun_prop

set_option maxHeartbeats 850000 in
theorem SquareData.formulas {K L : Set Chart} {A B : Set (Base × ℝ)}
    (H : SquareData K L A B) (k : IsCompact K) (l : IsCompact L)
    (a : IsCompact A) (b : IsCompact B)
    (u : Varies H.P.D H.P.r) (v : Varies H.Q.D H.Q.r) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ᶠ t in 𝓝 z, Formulas K L A B t := by
  obtain ⟨z,hz,d⟩ := Square.active H.k H.v H.n
  refine ⟨z,fun e => by simp [e] at hz,?_⟩
  filter_upwards [d] with t ht
  have nt : t ≠ 0 := fun e => by have := ht.1; simp [e] at this
  have nz : Complex.exp t ≠ Complex.exp (-t) := by
    intro e
    have j := congrArg (fun w : ℂ => ‖w‖) e
    simp only [Complex.norm_exp,Complex.neg_re,Real.exp_eq_exp] at j
    linarith [ht.1]
  obtain ⟨x,hx,p⟩ := H.first
  obtain ⟨y,hy,q⟩ := H.second
  refine ⟨H.P.col t,H.P.opp.col t,fun g => scale (Square.coefficients H.C t) (H.Q.col t g),
    fun g => scale (Square.coefficients H.C t) (H.Q.opp.col t g),
    H.P.full_col t ht.1 u,(H.Q.full_col t ht.1 v).scale_by ht.2,?_,?_,
    p.roofs hx a nt,(q.roofs hy b nt).scale_by ht.2,?_⟩
  · exact cont_minors (H.P.continuous_col t) (H.P.opp.continuous_col t)
  · exact cont_minors (cont_scale (H.Q.continuous_col t) _) (cont_scale (H.Q.opp.continuous_col t) _)
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure (Base × Base)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure Chart).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  intro f g
  have r := H.diff.neg H.sym
  rw [opposite] at r
  exact ⟨H.sum.transform k H.k H.v nt nz f g,
    (congrArg (fun w => t^2*w) (laplace_neg k _)).trans
      ((H.sum.neg H.sym).transform k.neg H.k H.v nt nz f g),
    H.diff.transform l H.k H.v nt nz f g,
    (congrArg (fun w => t^2*w) (laplace_neg l _)).trans
      (r.transform l.neg H.k H.v nt nz f g)⟩

end Fibre.Modes

local notation "Plane" => ℝ × ℝ
local notation "E₆" => EuclideanSpace ℝ (Fin 6)

/-- The square-section test with geometric chart hypotheses. There
are no transform, determinant, or analytic rank assumptions. -/
theorem productPair_of_squares {K L P Q : Set E₆} (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (k' : IsCompact Q) (v' : Convex ℝ Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    {p q : E₆ →ₗ[ℝ] Plane} {l m : E₆ →ₗ[ℝ] ℝ} {r u : E₆ → ℝ}
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (h : ScaledSections P (directions Q) l r) (g : ScaledSections Q (directions P) m u)
    (a : Source ((p.prod l) '' P)) (b : Source ((q.prod m) '' Q))
    (e : E₆ ≃ₗ[ℝ] Modes.Chart) (s t : Modes.Chart)
    (H : Modes.SquareData ((fun x => e x - s) '' K) ((fun x => e x - t) '' L)
      ((p.prod l) '' P) ((q.prod m) '' Q)) :
    ((∀ x ∈ P, ∀ y ∈ P, r x = r y) ∨ (∀ x ∈ Q, ∀ y ∈ Q, u x = u y)) ∧ ProductPair K L := by
  apply productPair_of_modes hK hL eq bad sum k v k' v' dp dq kp kq h g
  intro left right
  have ce : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have u₁ : Modes.Varies H.P.D H.P.r := by
    obtain ⟨_,pos,int⟩ := H.first
    by_contra n
    exact left (h.constant_of_equalSlices k kp
      (Modes.Profile.equalSlices_of_not_varies a int pos n))
  have u₂ : Modes.Varies H.Q.D H.Q.r := by
    obtain ⟨_,pos,int⟩ := H.second
    by_contra n
    exact right (g.constant_of_equalSlices k' kq
      (Modes.Profile.equalSlices_of_not_varies b int pos n))
  exact ⟨a,b,e,s,t,H.formulas (hK.compact.image (ce.sub continuous_const))
    (hL.compact.image (ce.sub continuous_const)) a.compact b.compact u₁ u₂⟩

end Matheron
