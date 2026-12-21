import CommonBand
import PlanarFiniteness

/-! The first positive branch in the support normalization is exactly
the first zero used in the four-direction test, in every linear chart. -/
open Set MeasureTheory ConvexBody Matheron.Boundary Matheron.Liu Matheron.Mean
  Matheron.Spectrum Matheron.FourRays
open scoped Real RealInnerProductSpace Pointwise ComplexConjugate
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "U" => ({0}ᶜ : Set X)
variable {T : Figure}

private theorem chart (ν : X ≃L[ℝ] (ℝ × ℝ)) {v : ℝ × ℝ} (hv : v.1^2+v.2^2 = 1) :
    ∃ u : X, u ≠ 0 ∧ ∀ x, ⟪u,x⟫ = v.1 * (ν x).1 + v.2 * (ν x).2 := by
  let f := (v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).comp ν.toContinuousLinearMap
  obtain ⟨u,eq⟩ := (InnerProductSpace.toDual ℝ X).surjective f
  have rep (x : X) : ⟪u,x⟫ = v.1 * (ν x).1 + v.2 * (ν x).2 := by
    change (InnerProductSpace.toDual ℝ X u) x = f x
    rw [eq]
  refine ⟨u,?_,rep⟩
  intro z
  have id := rep (ν.symm v)
  rw [z,inner_zero_left,ν.apply_symm_apply,← sq,← sq,hv] at id
  exact zero_ne_one id

theorem VanishesOn.higher {L : RadialLaw T}
    {μ : Measure ↥(frontier (T : Set X))} [IsProbabilityMeasure μ]
    {n : ℕ} (zero : VanishesOn L μ n) (np : Nonpolygon T) : 0 < n := by
  by_contra! h
  obtain rfl := Nat.eq_zero_of_le_zero h
  have bad : ¬ FourHull (T : Set X) := by
    rintro ⟨p,q,e⟩
    exact np.infinite ⟨{p,q,-p,-q},by simp,e⟩
  let ν : X ≃L[ℝ] (ℝ × ℝ) :=
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (LinearEquiv.finTwoArrow ℝ ℝ)).toContinuousLinearEquiv
  obtain ⟨v,hv,avoid⟩ := first_curve_uncovered np.body np.sym bad ν
    (fun _ : Unit => μ) (fun _ => inferInstance)
  obtain ⟨u,hu,rep⟩ := chart ν hv
  have eq (s : ℝ) (x : X) : wave ν (fun _ => π*s) v x = Complex.exp (frequency u s x) := by
    unfold wave
    change _ = Complex.exp (imaginary s * (⟪u,x⟫ : ℂ))
    rw [rep,Complex.ofReal_mul,mul_comm _ Complex.I,← mul_assoc]
    rfl
  have eval (s : ℝ) : areaRay (T : Set X) ν v (π*s) = Fibre.laplace (T : Set X) (frequency u s) := by
    unfold areaRay Fibre.laplace
    simp_rw [eq]
  have pos := L.pos u hu
  have b := L.bounds 0 u hu
  have start : 0 < L.r 0 u := pos_of_mul_pos_left (by simpa using
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < ↑(0:ℕ)+1) b.1)) pos.le
  have least := first_least (planar_profiles np.body np.sym bad ν) hv
  have e : firstZero (T : Set X) ν v = π * L.r 0 u := by
    apply le_antisymm (least.2 ⟨mul_pos Real.pi_pos start,by
      rw [eval]; exact (L.roots u hu _ start).mpr ⟨0,rfl⟩⟩)
    obtain ⟨spos,z⟩ := least.1
    let s := firstZero (T : Set X) ν v / π
    have es : π*s = firstZero (T : Set X) ν v := mul_div_cancel₀ _ Real.pi_pos.ne'
    have root := eval s
    rw [es,z] at root
    obtain ⟨j,ej⟩ := (L.roots u hu s (div_pos spos Real.pi_pos)).mp root.symm
    rw [← es,ej]
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    rcases j with _|j
    · exact le_rfl
    apply (mul_le_mul_iff_left₀ pos).mp
    exact b.2.trans ((by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j] :
      (↑(0:ℕ):ℝ)+2 ≤ ↑(j+1:ℕ)+1).trans (L.bounds (j+1) u hu).1)
  apply avoid ()
  have point (p : X) : wave ν (firstZero (T : Set X) ν) v p =
      Complex.exp (frequency u (L.r 0 u) p) := by
    rw [← eq]
    simp only [wave,e]
  simp_rw [point]
  exact zero u hu

end Matheron.DoubleTilt
