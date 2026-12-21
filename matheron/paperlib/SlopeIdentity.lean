import JetRatio
import SectionPeaks

/-! A rational law on a residual set of slopes for the actual four-dimensional
sections. The same exceptional set of slopes works for all covectors. -/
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

namespace Peaks
local notation "Wᵣ" => ((X₂ × X₂) →L[ℝ] ℝ)

def unsigned (φ : E ≃L[ℝ] Coords) (s : ℝ) := axis (first φ (ray s))

theorem section_jets (hK : Body K) (hL : Body L) (a : Chart K I J φ (p+q))
    (b : Chart L I (-J) φ (p + -q)) (di : Body (base I)) (k : IsCompact J) (j : J.Nonempty)
    (left : ∀ z, exponentialTransform K z = f z * g z)
    (right : ∀ z, exponentialTransform L z = f z * g (-z))
    (an : AnalyticOnNhd ℂ (recentered g q) univ) {d : ℕ}
    (expan : ∀ m ∈ pencil (first φ), Along (recentered g q) m d) :
    ∀ᶠ s in residual ℝ, ∀ (F : Family I) (i : F.idx), F.slope i = s →
      ∀ w : W, Fibre.laplace (verticalSum J (F.sets i)) w *
        ((-1:ℂ)^d * lineJet (recentered g q) d (unsigned φ s) (-dual φ w)) =
        Fibre.laplace (verticalSum J (F.sets i)) (-w) *
          lineJet (recentered g q) d (unsigned φ s) (dual φ w) := by
  obtain ⟨c,nz,lim⟩ := marginal_limits φ
  filter_upwards [lim hK a di j,lim hL b di j.neg] with s h l F i eq w
  subst s
  have e := expan _ (signed_mem (first φ) i.2 (F.slope i))
  have cross := leading_cross an e (h F i rfl w) (l F i rfl w) (dual φ w) (by
    intro t
    unfold Marginal
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact congrArg (fun x : ℂ => x / (laplace (base I) (t • normal i) : ℂ))
      (product left right p q (dual φ w + (t:ℂ) • axis (first φ (normal i)))))
  have scale : axis (first φ ((i.2:ℝ) • ray (F.slope i))) =
      ((i.2:ℝ):ℂ) • unsigned φ (F.slope i) := by rw [unsigned,map_smul,axis_scale]
  rw [reflected k i w,scale,lineJet_smul an,lineJet_smul an] at cross
  have nn := pow_ne_zero d (Complex.ofReal_ne_zero.mpr i.2.ne)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero nz (Complex.exp_ne_zero (w (0,F.shift i)))) nn)
  linear_combination cross

/-- Select the direction set before the section family. The nonzero
denominator is certified by evaluation at one fixed real slope near w = 0. -/
theorem slope_law (hK : Body K) (hL : Body L) (a : Chart K I J φ (p+q))
    (b : Chart L I (-J) φ (p + -q)) (di : Body (base I)) (k : IsCompact J) (j : J.Nonempty)
    (left : ∀ z, exponentialTransform K z = f z * g z)
    (right : ∀ z, exponentialTransform L z = f z * g (-z))
    (af : AnalyticOnNhd ℂ f univ) (ag : AnalyticOnNhd ℂ g univ)
    (ug : UniformExpansion (recentered g q) (pencil (first φ))) :
    ∃ R ∈ residual ℝ, ∀ F : Family I, F.slopes ⊆ R → SlopeGerm F (sectionLaplace J) := by
  have div : TransformDivisor K g := ⟨f,af,fun z => (left z).trans (mul_comm _ _)⟩
  have an := analytic_recentered ag q
  obtain ⟨d,e,fin⟩ := generic_degree hK (div.recenter q) an ug
  have jets := section_jets hK hL a b di k j left right an e
  obtain ⟨_,pol⟩ := (chartOf (first φ)).jet_polynomials ug d
  obtain ⟨s,ns⟩ := fin.exists_notMem
  let v (w : Wᵣ) := dual φ (Complex.ofRealCLM.comp w)
  have cont : Continuous (fun w : Wᵣ => lineJet (recentered g q) d (unsigned φ s) (-v w)) := by
    refine (analytic_lineJet an d _).continuous.comp ?_
    unfold v dual
    fun_prop
  have top : lineJet (recentered g q) d (unsigned φ s) (-v 0) ≠ 0 := by
    rw [show v 0 = 0 by ext; simp [v,dual],neg_zero]
    exact ns
  refine ⟨_,jets,fun F sub => ?_⟩
  filter_upwards [cont.continuousAt.eventually_ne top] with w nz
  obtain ⟨P,_,hp⟩ := pol (v w)
  obtain ⟨Q,_,hq⟩ := pol (-v w)
  have nQ : Q ≠ 0 := by
    intro bad
    have z := hq (s:ℂ)
    rw [bad,Polynomial.eval_zero,dir_eq] at z
    exact nz z.symm
  refine ⟨P,Polynomial.C ((-1:ℂ)^d) * Q,mul_ne_zero
    (Polynomial.C_ne_zero.mpr (pow_ne_zero d (neg_ne_zero.mpr one_ne_zero))) nQ,
    ∅,finite_empty,fun i _ => ?_⟩
  rw [Polynomial.eval_mul,Polynomial.eval_C,hq,hp,dir_eq]
  rw [sectionLaplace,sectionLaplace,ContinuousLinearMap.comp_neg]
  have hs := sub (show F.slope i ∈ F.slopes from i.1.property)
  exact hs F i rfl (Complex.ofRealCLM.comp w)

end Peaks
end Matheron.DoubleTilt
