import SlopeIdentity
import RecurrentGrid
import FourSums

/-! Apply the section law first to K,L, then to K,-L in exchanged
coordinates. All later tests apply to the very same restricted grid. -/
open Set Filter MeasureTheory Matheron.Contact Matheron.Liu Matheron.Boundary Matheron.Mean
open scoped Topology Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "W" => ((X₂ × X₂) →L[ℝ] ℂ)
local notation "Coords" => ((X₂ × X₂) × X₂)
local notation "Iso" => (Y ≃L[ℝ] (X₂ × X₂))
variable {φ : E ≃L[ℝ] Coords} {K L P Q : Set E} {p q : E}
    {f g : V → ℂ} {I J : Set (X₂ × X₂)} {F : Family I} {G : Family J}

private theorem plot_neg (π σ : E →ₗ[ℝ] X₂) (Q : Set E) (q : E) :
    plot π σ (-Q) (-q) = -plot π σ Q q := by
  ext z
  rw [Set.mem_neg]
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨-x,hx,?_⟩
    dsimp only
    rw [show -x-q = -(x - -q) by abel,map_neg,map_neg]
    rfl
  rintro ⟨x,hx,h⟩
  refine ⟨-x,neg_mem_neg.mpr hx,?_⟩
  dsimp only
  rw [show -x - -q = -(x-q) by abel,map_neg,map_neg]
  exact (congrArg Neg.neg h).trans (neg_neg z)

private theorem row_law (φ : E ≃L[ℝ] Coords) (hK : Body K) (hL : Body L)
    (sum : K = P+Q) (diff : L = P-Q) (hp : p ∈ P) (hq : q ∈ Q)
    (ka : ∀ z, (φ z).1.1 = 0 ↔ z ∈ directions Q)
    (kb : ∀ z, (φ z).1.2 = 0 ↔ z ∈ directions P)
    (hi : FullPlot (plot (rowMap φ) (fibreMap φ) P p))
    (hj : FullPlot (plot (colMap φ) (fibreMap φ) Q q))
    (left : ∀ z, exponentialTransform K z = f z * g z)
    (right : ∀ z, exponentialTransform L z = f z * g (-z))
    (af : AnalyticOnNhd ℂ f univ) (ag : AnalyticOnNhd ℂ g univ)
    (ug : UniformExpansion (recentered g q) {i | ∀ z ∈ directions Q, i z = 0}) :
    ∃ R ∈ residual ℝ, ∀ F : Family (plot (rowMap φ) (fibreMap φ) P p), F.slopes ⊆ R →
      SlopeGerm F (sectionLaplace (plot (colMap φ) (fibreMap φ) Q q)) := by
  have neg := chart_of_sum (φ := φ) (diff.trans (sub_eq_add_neg P Q)) hp
    (neg_mem_neg.mpr hq) (by rw [dir_neg]; exact ka) kb
  rw [plot_neg] at neg
  refine Peaks.slope_law hK hL (chart_of_sum sum hp hq ka kb) neg hi.base_body
    hj.compact (hj.full.mono interior_subset) left right af ag (restrict_expansion ug ?_)
  intro u z hz
  rw [first,ContinuousLinearMap.adjoint_inner_left]
  change ⟪u,(φ z).1.1⟫ = 0
  rw [(ka z).mpr hz,inner_zero_right]

/-- These two facts are retained together. Repetition only requires a
countability proof on this final family. -/
structure SectionLaw (F : Family I) (J : Set (X₂ × X₂)) : Prop where
  germ : SlopeGerm F (sectionLaplace J)
  recurrent : F.Recurrent

theorem SectionLaw.no_extension (law : SectionLaw F J) (few : (range F.sets).Countable)
    (cmp : SegmentComparison F J) (i k : F.idx) {a : X₂} (na : a ≠ 0) :
    F.sets k ≠ F.sets i + rod a :=
  law.recurrent.no_extension few law.germ cmp i k na

theorem section_grid (φ : E ≃L[ℝ] Coords) (hK : Body K) (hL : Body L)
    (fac : Factorization K L f g) (sum : K = P+Q) (diff : L = P-Q) (hp : p ∈ P) (hq : q ∈ Q)
    (ka : ∀ z, (φ z).1.1 = 0 ↔ z ∈ directions Q)
    (kb : ∀ z, (φ z).1.2 = 0 ↔ z ∈ directions P)
    (hi : FullPlot (plot (rowMap φ) (fibreMap φ) P p))
    (hj : FullPlot (plot (colMap φ) (fibreMap φ) Q q))
    (uf : UniformExpansion (recentered f p) {i | ∀ z ∈ directions P, i z = 0})
    (ug : UniformExpansion (recentered g q) {i | ∀ z ∈ directions Q, i z = 0})
    {U : Family (plot (rowMap φ) (fibreMap φ) P p)}
    {T : Family (plot (colMap φ) (fibreMap φ) Q q)}
    (grid : CentredGrid U T) (t : Tracked K P Q (rowMap φ) (fibreMap φ) p U)
    (u : Tracked K Q P (colMap φ) (fibreMap φ) q T) :
    let A := plot (rowMap φ) (fibreMap φ) P p
    let B := plot (colMap φ) (fibreMap φ) Q q
    ∃ (F : Family A) (G : Family B), CentredGrid F G ∧
      Tracked K P Q (rowMap φ) (fibreMap φ) p F ∧ Tracked K Q P (colMap φ) (fibreMap φ) q G ∧
      SectionLaw F B ∧ SectionLaw G A := by
  obtain ⟨R,hr,a⟩ := row_law φ hK hL sum diff hp hq ka kb hi hj
    fac.left fac.right fac.analyticA fac.analyticB ug
  let ψ := φ.trans ((LinearEquiv.prodComm ℝ X₂ X₂).prodCongr
    (LinearEquiv.refl ℝ X₂)).toContinuousLinearEquiv
  have rev : -L = Q-P := by rw [diff,sub_eq_add_neg,neg_add,neg_neg,add_comm,sub_eq_add_neg]
  have right (v : V) : exponentialTransform (-L) v = g v * f (-v) := by
    refine (neg_laplace hL.compact v).trans ?_
    change exponentialTransform L (-v) = _
    rw [fac.right,neg_neg,mul_comm]
  obtain ⟨S,hs,b⟩ := row_law ψ hK (reflected_body hL) (sum.trans (add_comm _ _))
    rev hq hp kb ka hj hi (fun z => (fac.left z).trans (mul_comm _ _)) right fac.analyticB fac.analyticA uf
  obtain ⟨_,hd,d,rd⟩ := select_recurrent U hr
  obtain ⟨_,he,e,re⟩ := select_recurrent T hs
  exact ⟨keep U hd,keep T he,keep_grid grid hd he,t.keep hd,u.keep he,
    ⟨a _ (fun _ x => d x.2),rd⟩,⟨b (keep T he) (fun _ x => e x.2),re⟩⟩

end Matheron.DoubleTilt
