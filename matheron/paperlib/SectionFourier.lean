import EndsModuli
import OppositeFibres
import SelectedSix
import ChartLeading
import HorizontalJets

/-! A single horizontal expansion identifies the covariogram of a
generic thickened section. Only imaginary transverse tests are needed. -/
open Set MeasureTheory Module Filter Matheron.Contact Matheron.Liu
open scoped Topology ComplexConjugate Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))
variable {K L P Q : Set E} {e : Frame} {f g : V → ℂ} {p : E} {a : X}

def verticalTest (e : Frame) (ξ : Y) : V :=
  (Liu.point ξ 0).comp ((ContinuousLinearMap.snd ℝ X Y).comp e.toContinuousLinearMap)

/-- No common degree is required. Only the restriction to one
imaginary transverse argument and real tilt parameters occurs. -/
def SectionPolynomial (f : V → ℂ) (e : Frame) (u : X) (ξ : Y) : Prop :=
  ∃ B : Polynomial ℂ, ∀ t : ℝ,
    f (verticalTest e ξ + (t:ℂ) • baseAxis e u) = B.eval (t:ℂ)

theorem section_polynomial_of_expansion
    (ker : ∀ z, (e z).1 = 0 ↔ z ∈ directions P)
    (ef : UniformExpansion f {i | ∀ z ∈ directions P, i z = 0}) (u : X) (ξ : Y) :
    SectionPolynomial f e u ξ := by
  obtain ⟨d,h⟩ := ef
  have al : Along f (baseAxis e u) d := by
    apply h
    intro z hz
    change (⟪u,(e z).1⟫:ℂ) = 0
    rw [(ker z).mpr hz,inner_zero_right,Complex.ofReal_zero]
  obtain ⟨B,_,eq⟩ := al.polynomial (verticalTest e ξ)
  exact ⟨B,fun t => eq t⟩

private theorem test_bar (e : Frame) (ξ : Y) (a : X) (t : ℝ) :
    bar (verticalTest e ξ + (-(t:ℂ)) • baseAxis e a) =
      -(verticalTest e ξ + (t:ℂ) • baseAxis e a) := by
  apply ContinuousLinearMap.ext
  intro z
  have neg : bar (Liu.point ξ 0) = -Liu.point ξ 0 := by
    rw [← point_bar,← point_reflect,neg_zero]
  change conj (Liu.point ξ 0 (e z).2 + (-(t:ℂ)) * (⟪a,(e z).1⟫:ℂ)) =
    -(Liu.point ξ 0 (e z).2 + (t:ℂ) * (⟪a,(e z).1⟫:ℂ))
  rw [map_add,← bar_apply,neg,_root_.neg_apply,map_mul,map_neg,
    Complex.conj_ofReal,Complex.conj_ofReal,neg_mul,neg_add]

private def valueAt (J : Set (X × Y)) (a : X) (ξ : Y) (t : ℝ) :=
  Fibre.laplace J (jointAxis a (Liu.point ξ 0) t)

private theorem vertical_norms (hK : Body K) (hL : Body L) (fact : Factorization K L g f)
    (sum : K = Q+P) (diff : L = Q + -P) (vert : ∀ y ∈ P, (e y).1 = (e p).1)
    {ξ : Y} (al : SectionPolynomial (recentered f p) e a ξ) :
    let A := Prod.snd '' (e '' P)
    let J := e '' Q
    ∃ (B : Polynomial ℂ) (H : ℝ → ℝ), ∀ t : ℝ,
      ‖valueAt (verticalSum J A) a ξ t‖ = H t * ‖B.eval (t:ℂ)‖ ∧
      ‖valueAt (verticalSum J (-A)) a ξ t‖ = H t * ‖B.eval (-(t:ℂ))‖ := by
  let : (volume : Measure (X × Y)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  intro A J
  let v := verticalTest e ξ
  let i := baseAxis e a
  obtain ⟨B,test⟩ := al
  have pol (t : ℝ) : recentered f p (v + (t:ℂ) • i) = B.eval (t:ℂ) := test t
  obtain ⟨c,nz,lin⟩ := Fibre.linear_laplace e
  have neg (y) (hy : y ∈ -P) : (e y).1 = -(e p).1 := by
    have h := vert (-y) hy
    rw [map_neg,Prod.fst_neg] at h
    rw [← h,neg_neg]
  have ck : (fun z => e z - ((e p).1,0)) '' K = verticalSum J A := by
    rw [sum,thicken_image vert]
  have cl : (fun z => e z - (-(e p).1,0)) '' L = verticalSum J (-A) := by
    rw [diff,thicken_image neg,negative_vertical]
  refine ⟨B,fun t => ‖g (v+(t:ℂ) • i)‖ * ‖Complex.exp (v p)‖ / ‖c‖,fun t => ?_⟩
  let w := jointAxis a (Liu.point ξ 0) t
  let z := v+(t:ℂ) • i
  have ew : w.comp e.toContinuousLinearMap = z := by
    apply ContinuousLinearMap.ext
    intro x
    change (⟪t • a,(e x).1⟫:ℂ) + v x = v x + (t:ℂ) * (⟪a,(e x).1⟫:ℂ)
    rw [real_inner_smul_left,Complex.ofReal_mul,add_comm]
  have ep : w ((e p).1,0) = z p - v p := by
    change (⟪t • a,(e p).1⟫:ℂ) + Liu.point ξ 0 0 = v p + (t:ℂ) * (⟪a,(e p).1⟫:ℂ) - v p
    rw [map_zero,add_zero,real_inner_smul_left,Complex.ofReal_mul]
    ring
  have scale {C : Set E} (k : IsCompact C) (s : X × Y) :
      c * Fibre.laplace ((fun x => e x-s) '' C) w =
        Complex.exp (-w s) * exponentialTransform C z := by
    rw [show (fun x => e x-s) '' C = (fun x => x-s) '' (e '' C) by rw [image_image],
      Fibre.translate_laplace (k.image e.continuous),mul_left_comm,← lin k,ew]
  have left : c * valueAt (verticalSum J A) a ξ t = g z * Complex.exp (v p) * B.eval (t:ℂ) := by
    change c * Fibre.laplace (verticalSum J A) w = _
    rw [← ck,scale hK.compact,ep,fact.left,← pol,recentered]
    change Complex.exp (-(z p-v p)) * (g z * f z) =
      g z * Complex.exp (v p) * (f z * Complex.exp (-z p))
    rw [neg_sub,sub_eq_add_neg,Complex.exp_add]
    ring
  have reflValue : recentered f p (-z) = conj (B.eval (-(t:ℂ))) := by
    rw [← Complex.ofReal_neg,← pol,Complex.ofReal_neg,show -z = bar (v+(-(t:ℂ)) • i) from (test_bar e ξ a t).symm,
      recentered,recentered,fact.hermitianB,bar_apply,map_mul,← Complex.exp_conj,map_neg]
  have right : c * valueAt (verticalSum J (-A)) a ξ t =
      g z * Complex.exp (-(v p)) * conj (B.eval (-(t:ℂ))) := by
    change c * Fibre.laplace (verticalSum J (-A)) w = _
    rw [← cl,scale hL.compact,show (-(e p).1,(0:Y)) = -((e p).1,(0:Y)) by simp,
      map_neg,neg_neg,ep,fact.right,← reflValue,recentered,_root_.neg_apply,neg_neg,
      sub_eq_add_neg,Complex.exp_add]
    ring
  have eq : ‖Complex.exp (-(v p))‖ = ‖Complex.exp (v p)‖ := by
    have h : bar v = -v := by
      have hb : bar (Liu.point ξ 0) = -Liu.point ξ 0 := by
        rw [← point_bar,← point_reflect,neg_zero]
      exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun hb (e x).2
    rw [← _root_.neg_apply,← h,bar_apply,Complex.exp_conj,Complex.norm_conj]
  have nc := norm_ne_zero_iff.mpr nz
  constructor
  · rw [← mul_div_cancel_left₀ ‖valueAt _ _ _ _‖ nc,← norm_mul,left,norm_mul,norm_mul,div_mul_eq_mul_div]
  · rw [← mul_div_cancel_left₀ ‖valueAt _ _ _ _‖ nc,← norm_mul,right,norm_mul,norm_mul,eq,
      Complex.norm_conj,div_mul_eq_mul_div]

private theorem vertical_limit {J : Set (X × Y)} {A : Set Y}
    (k : IsCompact J) (v : Convex ℝ J) (b : Body (Prod.fst '' J)) (h : Body A) :
    ∀ᶠ r in residual ℝ, ∀ s : ℝ, s ≠ 0 →
      let u := s • (unit2 0 + r • unit2 1)
      ∀ x, strictPeak J u x → ∀ ξ : Y, Tendsto (fun t =>
        valueAt (verticalSum J A) u ξ t / (laplace (Prod.fst '' J) (t • u) : ℂ))
        atTop (𝓝 (Fibre.laplace (sec4 J x + A) (Liu.point ξ 0))) := by
  have base := verticalSum_base J (h.full.mono interior_subset)
  have kt : IsCompact (verticalSum J A) :=
    k.add (h.compact.image (LinearMap.inr ℝ X Y).continuous_of_finiteDimensional)
  have vt : Convex ℝ (verticalSum J A) := v.add (h.convex.linear_image (LinearMap.inr ℝ X Y))
  have dm : Body (Prod.fst '' (verticalSum J A)) := by rwa [base]
  filter_upwards [peak_limit kt vt dm] with r hr s hs u x hx ξ
  have step := hr s hs x (by simpa only [strictPeak,base] using hx) (Liu.point ξ 0)
  rw [base,verticalSum_section] at step
  exact step

/-- One expansion suffices. The shape can depend on the slope, and
the section over the opposite support does not enter the identity. -/
theorem vertical_fourier (hK : Body K) (hL : Body L) (fact : Factorization K L g f)
    (sum : K = Q+P) (diff : L = Q + -P) (vert : ∀ y ∈ P, (e y).1 = (e p).1)
    (kq : IsCompact Q) (vq : Convex ℝ Q) (b : Body (Prod.fst '' (e '' Q)))
    (h : Body (Prod.snd '' (e '' P))) :
    ∀ᶠ r in residual ℝ, ∀ s : ℝ, s ≠ 0 →
      let u := s • (unit2 0 + r • unit2 1)
      ∀ x, strictPeak (e '' Q) u x →
        let A := Prod.snd '' (e '' P)
        let R := sec4 (e '' Q) x
        ∀ ξ : Y, SectionPolynomial (recentered f p) e u ξ →
        ‖exponentialTransform (R + A) (Liu.point ξ 0)‖ =
          ‖exponentialTransform (R + -A) (Liu.point ξ 0)‖ := by
  have k := kq.image e.continuous
  have v : Convex ℝ (e '' Q) := vq.linear_image e.toLinearEquiv.toLinearMap
  filter_upwards [vertical_limit k v b h,vertical_limit k v b (reflected_body h)]
    with r l m s hs u x hx A R ξ al
  obtain ⟨B,H,step⟩ := vertical_norms hK hL fact sum diff vert al
  let D (t : ℝ) := (laplace (Prod.fst '' (e '' Q)) (t • u) : ℂ)
  refine equal_modulus_limits B (H := fun t => H t / ‖D t‖)
    (l s hs x hx ξ).norm (m s hs x hx ξ).norm ?_ ?_
  · intro t
    rw [norm_div,(step t).1,div_mul_eq_mul_div]
  · intro t
    rw [norm_div,(step t).2,div_mul_eq_mul_div]

end Matheron.Boundary
