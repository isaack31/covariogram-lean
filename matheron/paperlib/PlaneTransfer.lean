import PlanePeak

/-! Transfer the four-sum identity into a quotient chart. The two
horizontal offsets are independent. Their phases cancel in pairs. -/
open Set MeasureTheory Filter Matheron.Contact Matheron.Liu
open scoped Topology Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "Frame" => (Y ≃L[ℝ] (X × X))
variable {R T A : Set Y} {e : Frame} {c d : X}

def PlanePeak.cross (J : Set (X × X)) (U V : Set X) : Prop :=
  ∀ w, Fibre.laplace (verticalSum J U) w * Fibre.laplace (verticalSum J (-V)) (-w) =
    Fibre.laplace (verticalSum J V) w * Fibre.laplace (verticalSum J (-U)) (-w)

private theorem paired_reflections (test : FourSum R T A (-A)) (a : IsCompact A)
    (r : IsCompact R) (t : IsCompact T) (w : Y →L[ℝ] ℂ) :
    Fibre.laplace (A+R) w * Fibre.laplace (A + -T) (-w) =
      Fibre.laplace (A+T) w * Fibre.laplace (A + -R) (-w) := by
  have eq := test.swap w
  rw [show -A+T = -(A + -T) by rw [neg_add,neg_neg],
    show -A+R = -(A + -R) by rw [neg_add,neg_neg],
    neg_laplace (a.add t.neg),neg_laplace (a.add r.neg)] at eq
  exact eq

theorem FourSum.plane_cross (test : FourSum R T A (-A)) (a : IsCompact A)
    (r : IsCompact R) (t : IsCompact T)
    (rc : ∀ p ∈ R, (e p).1 = c) (td : ∀ p ∈ T, (e p).1 = d) :
    PlanePeak.cross (e '' A) (Prod.snd '' (e '' R)) (Prod.snd '' (e '' T)) := by
  let : (volume : Measure (X × X)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨b,nz,map⟩ := Fibre.linear_laplace e
  have value {S : Set Y} {x : X} (k : IsCompact S) (hx : ∀ p ∈ S, (e p).1 = x)
      (w : (X × X) →L[ℝ] ℂ) :
      Fibre.laplace (verticalSum (e '' A) (Prod.snd '' (e '' S))) w =
      Complex.exp (-w (x,0)) * (Fibre.laplace (A+S) (w.comp e.toContinuousLinearMap) / b) := by
    rw [← thicken_image hx]
    have eq : (fun z => e z - (x,0)) '' (A+S) = (fun z => z - (x,0)) '' (e '' (A+S)) := by
      rw [image_image]
    rw [eq,Fibre.translate_laplace ((a.add k).image e.continuous)]
    have lift : Fibre.laplace (A+S) (w.comp e.toContinuousLinearMap) =
        b * Fibre.laplace (e '' (A+S)) w := map (a.add k) w
    rw [lift,mul_div_cancel_left₀ _ nz]
  have neg {S : Set Y} {x : X} (hx : ∀ p ∈ S, (e p).1 = x) :
      ∀ p ∈ -S, (e p).1 = -x := by
    intro p hp
    have m := hx (-p) hp
    rw [map_neg,Prod.fst_neg] at m
    rw [← m,neg_neg]
  intro w
  rw [← negative_vertical e T,← negative_vertical e R,
    value r rc,value t.neg (neg td),value t td,value r.neg (neg rc)]
  have eq := paired_reflections test a r t (w.comp e.toContinuousLinearMap)
  have sw : (-w).comp e.toContinuousLinearMap = -(w.comp e.toContinuousLinearMap) := rfl
  have flip (x : X) : -(-w) (-x,0) = -w (x,0) := by
    rw [show (-x,(0:X)) = -(x,0) by simp,_root_.neg_apply,map_neg,neg_neg]
  rw [sw,flip d,flip c,mul_mul_mul_comm,mul_mul_mul_comm (Complex.exp (-w (d,0))),
    div_mul_div_comm,div_mul_div_comm,eq,mul_comm (Complex.exp (-w (c,0)))]

end Matheron.Boundary
