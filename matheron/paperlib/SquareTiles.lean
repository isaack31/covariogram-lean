import SquareTensor

open Set MeasureTheory
open scoped Pointwise Classical
noncomputable section
namespace Matheron.Fibre.Modes
variable {P Q : Profile} {C : Set Base} {K : Set Chart} {t : ℂ}

def box (r : ℝ) : Set Base := Icc (-r) r ×ˢ Icc (-r) r

/-- Only the sum of the two coordinates of the translation matters.
A chart sends the two horizontal projections to the two copies of Base. -/
def Tiles (P Q : Profile) (C : Set Base) (K : Set Chart) : Prop :=
  ∀ x y, ∃ d : Base, d.1+d.2 = P.c x+Q.c y ∧
    fibre K (x,y) = if (x,y) ∈ P.D ×ˢ Q.D then
      (fun z => z - (-d)) '' (C + box (P.r x+Q.r y)) else ∅

theorem Tiles.neg (k : Tiles P Q C K) (sym : -C = C) : Tiles P.opp Q.opp C (-K) := by
  intro x y
  obtain ⟨d,e,h⟩ := k (-x) (-y)
  refine ⟨-d,by simpa [Profile.opp,add_comm] using congrArg Neg.neg e,?_⟩
  have E : fibre (-K) (x,y) = -fibre K (-x,-y) := rfl
  rw [E,h]
  change -(if (-x,-y) ∈ P.D ×ˢ Q.D then _ else _) =
    if (-x,-y) ∈ P.D ×ˢ Q.D then _ else _
  split
  · have central (r) : -(C + box r) = C + box r := by
      have b : -box r = box r := by
        ext p
        simp [box]
      rw [neg_add,sym,b]
    ext w
    rw [mem_neg]
    constructor
    · rintro ⟨z,hz,eq⟩
      refine ⟨-z,by rw [← central];exact neg_mem_neg.mpr hz,?_⟩
      simpa [sub_eq_add_neg,add_comm] using congrArg Neg.neg eq
    · rintro ⟨z,hz,eq⟩
      refine ⟨-z,by rw [← central];exact neg_mem_neg.mpr hz,?_⟩
      simpa [sub_eq_add_neg,add_comm] using congrArg Neg.neg eq
  · simp

private def verticalTest (t : ℂ) : Test :=
  (t • Complex.ofRealCLM).coprod (t • Complex.ofRealCLM)

private theorem plane_diag (A : Set Base) (t : ℂ) :
    Square.diag A t = laplace A (verticalTest t) := rfl

private theorem factor (x y r s t a b c : ℂ) :
    Complex.exp (t*(x+y)) * (a * Complex.exp (2*t*(r+s)) + b +
      c * Complex.exp (-(2*t*(r+s)))) =
    pair (Complex.exp (t*x)*Complex.exp (2*t*r),Complex.exp (t*x),
        Complex.exp (t*x)*Complex.exp (-(2*t*r)))
      (scale (a,b,c) (Complex.exp (t*y)*Complex.exp (2*t*s),Complex.exp (t*y),
        Complex.exp (t*y)*Complex.exp (-(2*t*s)))) := by
  simp only [pair,scale,mul_add,neg_add,Complex.exp_add]
  ring

theorem Tiles.transform (h : Tiles P Q C K) (k : IsCompact K)
    (kc : IsCompact C) (vc : Convex ℝ C)
    (ht : t ≠ 0) (nz : Complex.exp t ≠ Complex.exp (-t)) (f g : Test) :
    t^2 * laplace K (diagonal f g t) =
      pair (P.col t f) (scale (Square.coefficients C t) (Q.col t g)) := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [separate_plane k,← integral_const_mul,Profile.col,Profile.col,
    ← tensor P.k Q.k (P.summable t) (Q.summable t),
    ← integral_indicator (P.k.prod Q.k).measurableSet]
  apply integral_congr_ae
  filter_upwards with p
  obtain ⟨x,y⟩ := p
  obtain ⟨d,e,j⟩ := h x y
  simp only [j]
  by_cases hx : (x,y) ∈ P.D ×ˢ Q.D
  · simp only [hx,ite_true,indicator_of_mem]
    let r := P.r x + Q.r y
    have pos : 0 ≤ r := add_nonneg (P.pos _ hx.1) (Q.pos _ hx.2)
    have kb : IsCompact (C + box r) := kc.add (isCompact_Icc.prod isCompact_Icc)
    have u : -(verticalTest t (-d)) = t*(↑(P.c x)+↑(Q.c y)) := by
      rw [map_neg,neg_neg,← Complex.ofReal_add,← e]
      simp [verticalTest,mul_add]
    rw [plane_diag,translate_laplace kb,u,← plane_diag,mul_left_comm (t^2),
      mul_left_comm (t^2),show t^2 * Square.diag (C + box r) t = _ from Square.formula kc vc ht nz r pos]
    dsimp only [r]
    rw [Complex.ofReal_add]
    exact congrArg (fun z => Complex.exp (f x) * Complex.exp (g y) * z)
      (factor (P.c x) (Q.c y) (P.r x) (Q.r y) t (Square.coefficients C t).1
        (Square.coefficients C t).2.1 (Square.coefficients C t).2.2)
  · simp [hx,Square.diag,Z]

end Matheron.Fibre.Modes
