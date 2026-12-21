import SegmentRows

/-! Extend each coefficient from the real axes before choosing any
complex frequency. Multiplication by the complementary jet avoids
division, including where both the jet and a coefficient vanish. -/
open Set Filter MeasureTheory Matheron.Contact Matheron.Liu Matheron.Boundary
  Matheron.Boundary.Endpoint Matheron.Mean
open scoped Topology Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "W" => (X₂ →L[ℝ] ℂ)
local notation "Coords" => ((X₂ × X₂) × X₂)
variable {φ : E ≃L[ℝ] Coords} {K L P Q : Set E} {p q : E}
    {f g : V → ℂ} {a b : BaseContact K} {d l : ℕ} {k : ℕ → ℕ}
    {I J : Set (X₂ × X₂)} {F : Family I} {G : Family J}

open Polynomial
variable {P₀ : X₂ → ℂ → ℂ[X]}

theorem extend_coefficients (hK : Body K) (fact : Factorization K L f g)
    (rows : ∀ x, TiltRow K f g p q b.axis a.axis d l (axis (vertical φ x))
      (fibreRatio K a.frame a.x) (P₀ x)) :
    ∃ C : ℕ → W → ℂ, (∀ j, AnalyticOnNhd ℂ (C j) univ) ∧
      (∀ j x z, C j (z • Liu.axis x) = (P₀ x z).coeff j) ∧
      ∀ (s : ℂ) (w : W), let v := s • b.axis + pull φ w
        recentered (fibreRatio K a.frame a.x) (p+q) v =
          reversedJet (recentered g q) a.axis l 0 v *
            ∑ j ∈ Finset.range (d+1), C j w * s^j := by
  have ext (j : ℕ) : ∃ A : W → ℂ, AnalyticOnNhd ℂ A univ ∧
      ∀ x z, A (z • Liu.axis x) = (P₀ x z).coeff j := by
    obtain ⟨germ,ct,_⟩ := regular_coeff hK fact.analyticB fact.typeB rows j
    exact germ.extend ct (fun x => (rows x).analytic j)
  choose C hol line using ext
  refine ⟨C,hol,line,?_⟩
  intro s
  let L (w : W) := s • b.axis + pull φ w
  have al : AnalyticOnNhd ℂ L univ := analyticOnNhd_const.add ((pull φ).analyticOnNhd _)
  let A := recentered (fibreRatio K a.frame a.x) (p+q)
  let B := reversedJet (recentered g q) a.axis l 0
  have aa : AnalyticOnNhd ℂ A univ := analytic_recentered (fibreRatio_entire hK a) (p+q)
  have ab : AnalyticOnNhd ℂ B univ := by
    rw [show B = (fun v => (l.factorial:ℂ)⁻¹ * lineJet (recentered g q) l a.axis v) from
      funext (reversedJet_zero _ _ _)]
    exact fun v hv => analyticAt_const.mul
      (analytic_lineJet (analytic_recentered fact.analyticB q) l a.axis v hv)
  let D (w : W) := ∑ j ∈ Finset.range (d+1), C j w * s^j
  have ad : AnalyticOnNhd ℂ D univ := Finset.analyticOnNhd_fun_sum _
    (fun j _ => (hol j).mul analyticOnNhd_const)
  intro w
  refine sub_eq_zero.mp (from_axes ((aa.comp al (mapsTo_univ _ _)).sub
    ((ab.comp al (mapsTo_univ _ _)).mul ad)) ?_ w)
  intro x z
  apply sub_eq_zero.mpr
  change A (L (z • Liu.axis x)) = B (L (z • Liu.axis x)) * D (z • Liu.axis x)
  have evaluated : D (z • Liu.axis x) = (P₀ x z).eval s := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le ((rows x).degree z))]
    simp only [D,line]
  rw [evaluated]
  unfold L
  rw [map_smul,pull_axis]
  exact (rows x).product s z

theorem polynomial_slice {C : ℕ → W → ℂ} (an : ∀ j, AnalyticOnNhd ℂ (C j) univ)
    (d : ℕ) (w : W) :
    ∃ P : ℂ → ℂ[X], (∀ z, (P z).natDegree ≤ d) ∧
      (∀ j, Differentiable ℂ (fun z => (P z).coeff j)) ∧
      (∀ z, (P z).coeff d = C d (z • w)) ∧
      ∀ s z : ℂ, (P z).eval s = ∑ j ∈ Finset.range (d+1), C j (z • w) * s^j := by
  let P (z : ℂ) := ∑ j ∈ Finset.range (d+1), monomial j (C j (z • w))
  have cf (z : ℂ) (j : ℕ) : (P z).coeff j = if j ≤ d then C j (z • w) else 0 := by
    simp [P,coeff_monomial,Finsupp.single_apply]
  refine ⟨P,fun z => natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => ?_),?_,
    fun z => by rw [cf,ite_eq_left le_rfl],fun s z => ?_⟩
  · rw [cf,ite_eq_right (not_le.mpr hj)]
  · intro j
    by_cases h : j ≤ d
    · simp_rw [cf,ite_eq_left h]
      exact fun z => (an j _ (mem_univ _)).differentiableAt.comp z (along w).differentiableAt
    simp_rw [cf,ite_eq_right h]
    exact differentiable_const _
  simp only [P,eval_finsetSum,eval_monomial]

end Matheron.DoubleTilt
