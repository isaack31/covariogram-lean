import Oblique
import WindowSamples

/-! At the far pole both scaled coordinates change sign. The factor
removed from the exponent is computed at the full physical width. -/
open Set MeasureTheory Filter Matheron.Boundary
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.ArcChart
open Tangential Matheron.Contact.Oscillation
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "X₆" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (X₆ →L[ℝ] ℂ)
local notation "Frame" => (X₆ ≃L[ℝ] (X × Y))

variable {K : Set X₆} (A : ArcChart) (e : Frame)

private theorem folded {h l : ℝ} (ph : 0 < h) (pl : 0 < l)
    (t W a : ℝ) (v : V) (b : ℂ) (z : Base) (p : X) (y : Y)
    (ab : A.abscissa p = a*l*z.1) (dep : A.depth p / h = W+a*z.2) :
    let S := A.oblique K e ph pl t v (-b)
    let w := foldCap packFive W a t (z,y)
    (w ∈ S.body ↔ y ∈ sec4 (e '' K) p) ∧
    S.exponent w = v (e.symm (p,y)-A.sweepOrigin e) + b * (A.depth p:ℂ) := by
  intro S w
  have eq : A.obliqueChange e ph pl t (e.symm (p,y)) = w := by
    rw [A.obliqueChange_apply,e.apply_symm_apply]
    have div : A.abscissa p / l = a*z.1 := by rw [ab,mul_right_comm,mul_div_cancel_right₀ _ pl.ne']
    simp only [w,foldCap,div,dep]
    congr 1
    ring
  rw [← eq]
  constructor
  · change _ ∈ A.obliqueChange e ph pl t '' K ↔ (p,y) ∈ e '' K
    rw [(A.obliqueChange e ph pl t).injective.mem_set_image]
    exact ⟨fun hx => ⟨_,hx,e.apply_symm_apply _⟩,by
      rintro ⟨x,hx,he⟩
      rwa [← he,e.symm_apply_apply]⟩
  unfold S
  rw [A.oblique_exponent,e.apply_symm_apply,neg_mul,sub_neg_eq_add]

theorem oblique_weights (k : IsCompact K) (B : ArcChart)
    {H : ℝ} (pos : 0 < H) (flip : ∀ p, A.abscissa p = -B.abscissa p)
    (opp : ∀ p, A.depth p = H-B.depth p)
    {h l f g r s : ℕ → ℝ} (v : Input → V) (w : ℕ → ℂ) (i : Input)
    (ph : 0 < h i.1) (pl : 0 < l i.1) (a b t : ℝ)
    (fh : f i.1 = a*h i.1) (gl : g i.1 = a*l i.1)
    (rh : r i.1 = b*h i.1) (sl : s i.1 = b*l i.1) :
    let P := driftingEnds K e A B f g r s v (A.sweepOrigin e) (windowCoeff w H)
    let W := H/h i.1
    (A.oblique K e ph pl t (v i) (-windowCoeff w H i)).EndWeights packFive
      W a b t ((Real.exp (-(w i.1).re * H):ℂ) * E W) i.2.2 (P.upper i) (P.lower i) := by
  have front (z : Base) :
      A.abscissa (A.fromEnd (g i.1) (f i.1) z) = a*l i.1*z.1 ∧
      A.depth (A.fromEnd (g i.1) (f i.1) z) = f i.1*z.2 := by
    rw [gl]
    exact Prod.mk.inj (A.coords_fromEnd _ _ z)
  have back (z : Base) :
      A.abscissa (B.fromEnd (s i.1) (r i.1) z) = -b*l i.1*z.1 ∧
      A.depth (B.fromEnd (s i.1) (r i.1) z) = H - r i.1*z.2 := by
    have co : B.abscissa (B.fromEnd (s i.1) (r i.1) z) = s i.1*z.1 ∧
        B.depth (B.fromEnd (s i.1) (r i.1) z) = r i.1*z.2 := Prod.mk.inj (B.coords_fromEnd _ _ z)
    rw [flip,opp,co.1,co.2,sl,neg_mul,neg_mul]
    exact ⟨rfl,rfl⟩
  have upper (z : Base) (y : Y) := A.folded (K := K) e ph pl t 0 a (v i)
    (windowCoeff w H i) z _ y (front z).1 (by
      rw [(front z).2,fh,mul_right_comm,mul_div_cancel_right₀ _ ph.ne',zero_add])
  have lower (z : Base) (y : Y) := A.folded (K := K) e ph pl t (H/h i.1) (-b) (v i)
    (windowCoeff w H i) z _ y (back z).1 (by
      rw [(back z).2,sub_div,rh,mul_right_comm b,mul_div_cancel_right₀ _ ph.ne',neg_mul,
        sub_eq_add_neg])
  refine windowEnds_match k e A B f g r s v (A.sweepOrigin e) w pos.ne' _ _ a b t i
    (fun z y => (upper z y).1) ?_ (fun z y => (lower z y).1) ?_
  · intro z p y _
    exact (upper z y).2.trans (by rw [(front z).2])
  intro z p y _
  exact (lower z y).2.trans (by rw [(back z).2])

end Matheron.Contact.ArcChart
