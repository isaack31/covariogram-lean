import MomentSections
import MomentPrism
import ModeProduct

open Set Filter Module MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron
open Fibre Moments
namespace Fibre.Modes

private theorem raw_opp (P : Profile) (f : Test) : P.opp.raw f = P.raw (-f) := by
  funext n
  exact P.horizontal_opp (fun y => (y : ℂ)^n) f

private theorem reverse_diag (f g : Test) (t : ℂ) :
    diagonal (-f) (-g) (-t) = -diagonal f g t := by
  apply ContinuousLinearMap.ext
  intro x
  simp [diagonal]
  ring

theorem balance_of_pair {P Q : Profile} {k : Kernel} {K L : Set Chart}
    (hK : IsCompact K) (hL : IsCompact L) (h : SectionMoments P Q k K)
    (l : SectionMoments P Q.opp k L) (e : EvenKernel k)
    (eq : ∀ v, Fibre.pair K v = Fibre.pair L v) (f g : Test) :
    Balance k (P.raw f) (Q.raw g) (P.raw (-f)) (Q.raw (-g)) := by
  have a := (h.expands hK e f g).mul ((h.expands hK e (-f) (-g)).reverse e)
  have b := ((l.expands hL e (-f) (-g)).reverse e).mul (l.expands hL e f g)
  rw [raw_opp,raw_opp,neg_neg] at b
  apply a.unique b
  intro t
  have w := eq (diagonal f g t)
  unfold Fibre.pair at w
  rw [reverse_diag]
  linear_combination t^4 * w

end Fibre.Modes
open Fibre.Modes
local notation "E₆" => EuclideanSpace ℝ (Fin 6)

/-- A six-dimensional criterion under explicit planar moment identities.
The same kernel must describe the two families of sections. -/
theorem productPair_of_moments {K L P Q : Set E₆} (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (k' : IsCompact Q) (v' : Convex ℝ Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    {p q : E₆ →ₗ[ℝ] Base} {l m : E₆ →ₗ[ℝ] ℝ} {r u : E₆ → ℝ}
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (h : ScaledSections P (directions Q) l r) (g : ScaledSections Q (directions P) m u)
    (a : Source ((p.prod l) '' P)) (b : Source ((q.prod m) '' Q))
    (e : E₆ ≃ₗ[ℝ] Chart) (s t : Chart) {F G : Profile} {d : Kernel}
    {a₀ b₀ : ℝ} (z : F.c = fun _ => a₀) (w : G.c = fun _ => b₀)
    (ia : F.Intervals ((p.prod l) '' P) 0) (ib : G.Intervals ((q.prod m) '' Q) 0)
    (edges : Edges d)
    (plus : SectionMoments F G d ((fun x => e x - s) '' K))
    (minus : SectionMoments F G.opp d ((fun x => e x - t) '' L)) :
    ((∀ x ∈ P, ∀ y ∈ P, r x = r y) ∨ (∀ x ∈ Q, ∀ y ∈ Q, u x = u y)) ∧ ProductPair K L := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure (Base × Base)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure Chart).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have ce : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have alt := Profile.equal_intervals a b z w ia ib edges
    (balance_of_pair (hK.compact.image (ce.sub continuous_const))
      (hL.compact.image (ce.sub continuous_const)) plus minus edges.1
      ((affine_iff hK hL e s t).mp eq))
  have same := alt.imp (h.constant_of_equalSlices k kp) (g.constant_of_equalSlices k' kq)
  obtain ⟨x,hx⟩ := hK.full.mono interior_subset
  rw [sum] at hx
  obtain ⟨c,hc,y,hy,_⟩ := hx
  refine ⟨same,productPair_of_splits hK hL eq bad ?_⟩
  rcases same with left|right
  · exact splits_of_translates hK sum k v dq (h.translates ⟨c,hc⟩ left)
  · exact splits_of_translates hK (sum.trans (add_comm _ _)) k' v' dp (g.translates ⟨y,hy⟩ right)

end Matheron
