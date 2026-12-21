import RepeatedSections
import SectionFourier

/-! Individual generic sections are central for any failure of the
classification with a horizontal expansion. They need not be translates. -/
open Set MeasureTheory Module Filter Matheron.Contact Matheron.Liu
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))
variable {K L P Q : Set E} {e : Frame} {f g : V → ℂ} {p : E}

/-- Generic directions include both orientations at once. The centre
and even the dimension of the exposed section may vary. -/
def GenericCentres (J : Set (X × Y)) : Prop :=
  ∀ᶠ r in residual ℝ, ∀ b : ℝ, b ≠ 0 →
    ∃ x, strictPeak J (b • (unit2 0 + r • unit2 1)) x ∧ HasCentre (sec4 J x)

private theorem paired_of_fourier {R A : Set Y} (h : Body A)
    (k : IsCompact R) (v : Convex ℝ R) (n : R.Nonempty)
    (freq : ∀ ξ : Y, ‖exponentialTransform (R + A) (Liu.point ξ 0)‖ =
      ‖exponentialTransform (R + -A) (Liu.point ξ 0)‖) :
    ∀ w, Fibre.pair (A+R) w = Fibre.pair (A + -R) w := by
  have d := full_vertical_sum h k v n
  have l := full_vertical_sum h k.neg v.neg n.neg
  have eq : covariogram (A+R) = covariogram (-(A + -R)) := by
    apply covariogram_of_fourier d (reflected_body l)
    rw [add_comm A R,neg_add,neg_neg,add_comm (-A)]
    exact freq
  exact (covariogram_iff_exponential_product d l).mp (eq.trans (reflected_covariogram l).symm)

/-- Only the factor reflected between the bodies needs to be
polynomial on horizontal lines. No regularity of either base is used. -/
theorem generic_centres (hK : Body K) (hL : Body L) (fact : Factorization K L g f)
    (sum : K = Q+P) (diff : L = Q + -P)
    (kp : IsCompact P) (vp : Convex ℝ P) (ap : ¬ HasCentre P)
    (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    (d : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E) = 2)
    (ker : ∀ z, (e z).1 = 0 ↔ z ∈ directions P)
    (hp : p ∈ P)
    (ef : ∀ᶠ r in residual ℝ, ∀ s : ℝ, s ≠ 0 → ∀ ξ : Y,
      SectionPolynomial (recentered f p) e (s • (unit2 0 + r • unit2 1)) ξ)
    (no : ¬ Splits K) : GenericCentres (e '' Q) := by
  have vert (y) (hy : y ∈ P) : (e y).1 = (e p).1 := by
    rw [← sub_eq_zero,← Prod.fst_sub,← map_sub,ker]
    exact Submodule.subset_span ⟨y,hy,p,hp,rfl⟩
  have hA := vertical_body e ker kp vp ⟨p,hp⟩
  let f0 := (LinearMap.fst ℝ X Y).comp e.toLinearEquiv.toLinearMap
  have body : Body (Prod.fst '' (e '' Q)) := by
    rw [image_image]
    exact projected_body hK sum kq vq dp (p := f0) (Submodule.ext ker)
  have limits := vertical_fourier hK hL fact sum diff vert kq vq body hA
  unfold GenericCentres
  filter_upwards [limits,generic_exposed body,ef] with r freq exp pol b hb
  let u := b • (unit2 0 + r • unit2 1)
  obtain ⟨x,hx,maxi,face⟩ := exp b hb
  have peak : strictPeak (e '' Q) u x := by
    refine ⟨hx,fun y hy le => face y hy ?_⟩
    obtain ⟨w,hw,eq,mx⟩ := body.max_support 0 u
    change ⟪u,y⟫ = supportValue (Prod.fst '' (e '' Q)) 0 u
    rw [eq,sub_zero]
    have bound := mx y hy
    rw [sub_zero,sub_zero] at bound
    exact le_antisymm bound ((maxi w hw).trans le)
  refine ⟨x,peak,?_⟩
  by_contra asym
  have copy : StrictCopy (e '' Q) (sec4 (e '' Q) x) u :=
    ⟨x,0,hx,peak.2,by simp⟩
  exact no (split_of_section_pair hK sum kp vp ap kq vq dq d ker copy asym
    (fun k v n => paired_of_fourier hA k v n (fun ξ => freq b hb x peak ξ (pol b hb ξ))))

end Matheron.Boundary
