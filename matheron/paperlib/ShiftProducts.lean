import DualFourier

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
namespace Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => E →L[ℝ] ℂ


/-! Preparation for the L² Paley-Wiener theorem. The shift may change
the prefactor, but the exponential rate stays fixed for all shifts. -/

def reflected (F : V → ℂ) (v : V) := F (-v)

def shifted (A B : V → ℂ) (w : E) (v : V) := A (v + axis w) * B (v - axis w)

def Rate (F : V → ℂ) (R : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ v, ‖F v‖ ≤ M * Real.exp (R * ‖v‖)

variable {A B : (E →L[ℝ] ℂ) → ℂ}

theorem Rate.reflected_rate {R : ℝ} (h : Rate B R) : Rate (reflected B) R := by
  obtain ⟨M,pos,b⟩ := h
  exact ⟨M,pos,fun v => by simpa [reflected] using b (-v)⟩

theorem Rate.shift {R S : ℝ} (r : 0 ≤ R) (s : 0 ≤ S)
    (a : Rate A R) (b : Rate B S) (w : E) : Rate (shifted A B w) (R+S) := by
  obtain ⟨M,pm,m⟩ := a
  obtain ⟨N,pn,n⟩ := b
  refine ⟨M*N*Real.exp ((R+S)*‖axis w‖), by positivity, fun v => ?_⟩
  rw [shifted, norm_mul]
  refine le_trans (mul_le_mul (m _) (n _) (norm_nonneg _) (by positivity)) ?_
  rw [mul_mul_mul_comm M, ← Real.exp_add, mul_assoc (M*N), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg pm pn)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (norm_add_le v (axis w)) r,
    mul_le_mul_of_nonneg_left (norm_sub_le v (axis w)) s]

theorem shifted_formula (A B : V → ℂ) (w ξ : E) :
    coords (shifted A B w) ξ 0 = coords A ξ w * coords B ξ (-w) := by
  rw [coords, shifted, point_add, point_sub, zero_add, zero_sub]
  rfl

theorem shifted_analytic (a : AnalyticOnNhd ℂ A univ) (b : AnalyticOnNhd ℂ B univ)
    (w : E) : AnalyticOnNhd ℂ (shifted A B w) univ := by
  intro v _
  exact ((a _ (mem_univ _)).comp (analyticAt_id.add analyticAt_const)).mul
    ((b _ (mem_univ _)).comp (analyticAt_id.sub analyticAt_const))

theorem shifted_hermitian (a : ∀ v, A (bar v) = conj (A v))
    (b : ∀ v, B (bar v) = conj (B v)) (w : E) :
    ∀ v, shifted A B w (bar v) = conj (shifted A B w v) := by
  intro v
  have real : bar (axis w) = axis w := by rw [← point_zero, ← point_bar, neg_zero]
  rw [shifted, shifted, map_mul, ← a, ← b]
  unfold bar at real ⊢
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_sub, real]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}

theorem Factorization.swap (h : Factorization K L A B) : Factorization L K A (reflected B) := by
  obtain ⟨M,R,pm,pr,b⟩ := h.typeB
  refine ⟨h.analyticA, fun v _ => (h.analyticB _ (mem_univ _)).comp analyticAt_id.neg,
    h.typeA, ⟨M,R,pm,pr,fun v => by simpa [reflected] using b (-v)⟩,
    h.hermitianA, ?_, h.unit, h.right, ?_⟩
  · intro v
    simpa only [reflected, bar, ContinuousLinearMap.comp_neg] using h.hermitianB (-v)
  · intro v
    rw [reflected, neg_neg, h.left]

theorem Factorization.shift_modulus (hL : Body L) (h : Factorization K L A B) (w ξ : E) :
    ‖coords (shifted A B w) ξ 0‖ = ‖𝓕 (tilted L (fun _ => 1) w) ξ‖ := by
  rw [shifted_formula, transform_point hL, h.right, ← point_reflect, coords, coords,
    point_bar ξ (-w), h.hermitianB, norm_mul, norm_mul, Complex.norm_conj]

theorem Factorization.shift_square (hL : Body L) (h : Factorization K L A B) (w : E) :
    MemLp (fun ξ => coords (shifted A B w) ξ 0) 2 := by
  let : IsFiniteMeasure (volume.restrict L) := isFiniteMeasure_restrict.mpr hL.compact.measure_lt_top.ne
  obtain ⟨int,L2⟩ := tilted_Lp hL (memLp_const (1 : ℝ)) w
  have c := continuousOn_univ.mp (shifted_analytic h.analyticA h.analyticB w).continuousOn
  have cp : Continuous (fun ξ : E => point ξ 0) := by unfold point; fun_prop
  exact (int.memLp_fourier_two L2).mono (c.comp cp).aestronglyMeasurable
    (Eventually.of_forall fun ξ => (h.shift_modulus hL w ξ).le)


/-- The outstanding analytic theorem about L² inversion, independent
of a covariogram. A single compact support bound must work for every
prefactor with the given type. The compact set T may be added to the
container without changing the inverses. -/
def PaleyWiener (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∀ T : Set E, IsCompact T →
  ∃ C : Set E, Body C ∧ T ⊆ C ∧ ∀ F : (E →L[ℝ] ℂ) → ℂ,
    AnalyticOnNhd ℂ F univ → Rate F R → (∀ v, F (bar v) = conj (F v)) →
    MemLp (fun ξ => coords F ξ 0) 2 →
    ∃ f : E → ℝ, MemLp f 2 (volume.restrict C) ∧ ∀ ξ, 𝓕 (tilted C f 0) ξ = coords F ξ 0

/-- All analytic inputs to compact inversion are derived from (3.1)
for both orders. The actual Paley-Wiener theorem is an explicit input. -/
theorem Factorization.compact (hK : Body K) (hL : Body L) (h : Factorization K L A B)
    (pw : PaleyWiener E) : ∃ C : Set E, Body C ∧ CompactFactors K L C (coords A) (coords B) := by
  obtain ⟨M,R,pm,pr,m⟩ := h.typeA
  obtain ⟨N,S,pn,ps,n⟩ := h.typeB
  have ra : Rate A R := ⟨M,pm,m⟩
  have rb : Rate B S := ⟨N,pn,n⟩
  obtain ⟨C,hC,sub,inv⟩ := pw (R+S) (add_nonneg pr ps) (K ∪ L) (hK.compact.union hL.compact)
  have both {X Y : Set E} {J : (E →L[ℝ] ℂ) → ℂ} (hx : Body X) (hy : Body Y)
      (hxC : X ⊆ C) (data : Factorization X Y A J) (rj : Rate J S) :
      RealShifts X C (coords A) (coords J) := by
    refine ⟨hxC, fun ξ => ?_, fun w _ => ?_⟩
    · rw [transform_point hx, data.left]
      rfl
    · obtain ⟨f,int,id⟩ := inv (shifted A J w) (shifted_analytic data.analyticA data.analyticB w)
        (ra.shift pr ps rj w) (shifted_hermitian data.hermitianA data.hermitianB w)
        (data.shift_square hy w)
      exact ⟨f,int,fun ξ => (id ξ).trans (shifted_formula A J w ξ)⟩
  have reverse : coords (reflected B) = reverseFactor (coords B) := by
    funext ξ x
    rw [reverseFactor, coords, coords, reflected, point_reflect]
  have rhs := both hL hK (subset_trans subset_union_right sub) h.swap rb.reflected_rate
  rw [reverse] at rhs
  refine ⟨C,hC,coords_entire h.analyticA, coords_entire h.analyticB,
    coords_hermitian h.hermitianA, coords_hermitian h.hermitianB, ?_,
    coords_smooth h.analyticA, coords_smooth h.analyticB,
    both hK hL (subset_trans subset_union_left sub) h rb, rhs⟩
  rw [coords, point_zero, map_zero, h.unit]

end Matheron.Liu
