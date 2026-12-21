import ContactDivision
import TransverseContact

/-! A polynomial row of the transform, evaluated at signed real tilts,
gives the same reversed polynomial at the two opposite faces. A zero of
the leading coefficient would force first-order cancellation there. -/
open Set MeasureTheory Filter Polynomial Matheron.Liu
open scoped Topology
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {J : Set (X₂ × Y)} {T : Set Y} {u : X₂} {s d a : Y} {ℓ : Y →L[ℝ] ℂ}
    {P : ℂ → ℂ[X]} {B : ℝ → ℂ → ℂ} {n : ℕ}

private theorem top_degree (deg : ∀ z, (P z).natDegree ≤ n) (p0 : P 0 ≠ 0) :
    ∃ D : ℕ, (∀ z, (P z).natDegree ≤ D) ∧ ∃ z, (P z).coeff D ≠ 0 := by
  classical
  have ex : ∃ D : ℕ, ∀ z, (P z).natDegree ≤ D := ⟨n,deg⟩
  let D := Nat.find ex
  have bd : ∀ z, (P z).natDegree ≤ D := Nat.find_spec ex
  obtain ⟨z,nz,eq⟩ : ∃ z, P z ≠ 0 ∧ (P z).natDegree = D := by
    by_cases h : D = 0
    · exact ⟨0,p0,le_antisymm (bd 0) (by omega)⟩
    by_contra! no
    apply Nat.find_min ex (show D-1 < D by omega)
    intro z
    by_cases q : P z = 0
    · simp [q]
    have := no z q
    have := bd z
    omega
  refine ⟨D,bd,z,?_⟩
  rw [← eq,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr nz

private theorem reverse_row (deg : ∀ z, (P z).natDegree ≤ n)
    (coef : ∀ j, Differentiable ℂ (fun z => (P z).coeff j)) :
    ∃ H : ℝ × ℂ → ℂ, Continuous H ∧ (∀ z, DifferentiableAt ℝ (fun x => H (x,z)) 0) ∧
      (∀ z, H (0,z) = (P z).coeff n) ∧
      ∀ z : ℂ, ∀ t : ℝ, t ≠ 0 → H (t⁻¹,z) * (t:ℂ)^n = (P z).eval (t:ℂ) := by
  refine ⟨fun p => revSum (P p.2).coeff n p.1,?_,?_,fun z => revSum_zero _ _,?_⟩
  · unfold revSum
    exact continuous_finsetSum _ fun j _ =>
      ((coef j).continuous.comp continuous_snd).mul (by fun_prop)
  · intro z
    change DifferentiableAt ℝ (fun x => revSum (P z).coeff n x) 0
    unfold revSum
    apply DifferentiableAt.fun_sum
    intro j _
    exact (differentiableAt_const _).mul (by fun_prop)
  · intro z t ht
    rw [revSum_recover _ _ ht,eval_eq_sum_range' (Nat.lt_succ_of_le (deg z))]

/-- Reverse a single polynomial row at both ends, with independent
translations. In particular the denominator is common even if the
two limiting sections have different shapes. -/
theorem signed_division (s d : Y)
    (deg : ∀ z, (P z).natDegree ≤ n) (coef : ∀ j, Differentiable ℂ (fun z => (P z).coeff j))
    (nz : ∃ z, (P z).coeff n ≠ 0) (ab : ∀ t, Differentiable ℂ (B t))
    (row : ∀ t z, phaseMean J u 0 (z • ℓ) t = (P z).eval (t:ℂ) * B t z)
    : ∃ (H : ℝ × ℂ → ℂ) (F G : ℝ → ℂ → ℂ), Continuous H ∧
      AnalyticOnNhd ℂ (fun z => H (0,z)) univ ∧ (∃ z, H (0,z) ≠ 0) ∧
      (∀ z, H (0,z) = (P z).coeff n) ∧ (∀ z, DifferentiableAt ℝ (fun x => H (x,z)) 0) ∧
      (∀ t, Differentiable ℂ (F t)) ∧ (∀ t, Differentiable ℂ (G t)) ∧
      (∀ᶠ t in atTop, ∀ z, phaseMean J u s (z • ℓ) t = H (t⁻¹,z) * F t z) ∧
      (∀ᶠ t in atTop, ∀ z, phaseMean J (-u) d (z • ℓ) t = H (-t⁻¹,z) * G t z) := by
  obtain ⟨H,c,der,top,recover⟩ := reverse_row deg coef
  have an : AnalyticOnNhd ℂ (fun z => H (0,z)) univ := by
    simp_rw [top]
    exact Complex.analyticOnNhd_univ_iff_differentiable.mpr (coef n)
  let F (a : Y) (t : ℝ) (z : ℂ) := (t:ℂ)^n * B t z * Complex.exp (z * ℓ a)
  have whole (a t) : Differentiable ℂ (F a t) := ((ab t).const_mul _).mul (by fun_prop)
  have sign (a : Y) {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
      phaseMean J u a (z • ℓ) t = H (t⁻¹,z) * F a t z := by
    rw [phaseMean_shift,row,← recover z t ht]
    change Complex.exp (z * ℓ a) * _ = _
    unfold F
    ring
  refine ⟨H,F s,fun t => F d (-t),c,an,by simpa only [top] using nz,top,der,
    whole s,fun t => whole d (-t),?_,?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact sign s ht.ne'
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht z
    simpa only [phaseMean,smul_neg,neg_smul,inv_neg] using sign d (neg_ne_zero.mpr ht.ne') z

theorem phaseCancels.of_row (base : Body (Prod.fst '' J)) (k : IsCompact J)
    (kt : IsCompact T) (all : fits J T) (plus : tightFace J T u s) (minus : tightFace J T (-u) d)
    (deg : ∀ z, (P z).natDegree ≤ n) (coef : ∀ j, Differentiable ℂ (fun z => (P z).coeff j))
    (nz : ∃ z, (P z).coeff n ≠ 0) (ab : ∀ t, Differentiable ℂ (B t))
    (row : ∀ t z, phaseMean J u 0 (z • ℓ) t = (P z).eval (t:ℂ) * B t z)
    {w : ℂ} (zero : (P w).coeff n = 0) : phaseCancels J u s d (w • ℓ) := by
  obtain ⟨H,F,G,c,an,ne,top,der,af,ag,ep,em⟩ := signed_division s d deg coef nz ab row
  exact phaseCancels.of_division base k kt all plus minus c an ne
    (.of_forall af) (.of_forall ag) ep em ((top w).trans zero) (der w)

/-- If no frequency on the line gives cancellation, the effective
degree is attained throughout the line. -/
theorem degree_of_no_cancellation (base : Body (Prod.fst '' J)) (k : IsCompact J)
    (kt : IsCompact T) (all : fits J T)
    (plus : tightFace J T u s) (minus : tightFace J T (-u) d)
    (clear : ∀ z : ℂ, ¬ phaseCancels J u s d (z • ℓ))
    (deg : ∀ z, (P z).natDegree ≤ n) (coef : ∀ j, Differentiable ℂ (fun z => (P z).coeff j))
    (p0 : P 0 ≠ 0) (ab : ∀ t, Differentiable ℂ (B t))
    (row : ∀ t z, phaseMean J u 0 (z • ℓ) t = (P z).eval (t:ℂ) * B t z) :
    ∀ z, P z ≠ 0 ∧ (P z).natDegree = (P 0).natDegree := by
  obtain ⟨D,bd,nz⟩ := top_degree deg p0
  have live (z) : (P z).coeff D ≠ 0 := fun zero =>
    clear z (phaseCancels.of_row base k kt all plus minus bd coef nz ab row zero)
  have same (z) := le_antisymm (bd z) (le_natDegree_of_ne_zero (live z))
  intro z
  exact ⟨fun h => live z (by simp [h]),(same z).trans (same 0).symm⟩

/-- Under the transverse segment hypotheses the actual degree is the
same on every complex slice, even when the initial bound was padded. -/
theorem transverse_degree (base : Body (Prod.fst '' J)) (k : IsCompact J)
    (v : Convex ℝ J) (dim : Module.finrank ℝ Y = 2)
    {y : X₂} (hy : y ∈ Prod.fst '' J) (full : (interior (sliceAt J y)).Nonempty)
    (kt : IsCompact T) (vt : Convex ℝ T) (o : 0 ∈ T) (two : T.Nontrivial)
    (area : 0 < volume.real (sweep T a 1)) (axis : ∀ z ∈ T, ℓ z = 0) (all : fits J T)
    (plus : tightFace J T u s) (minus : tightFace J T (-u) d)
    (deg : ∀ z, (P z).natDegree ≤ n) (coef : ∀ j, Differentiable ℂ (fun z => (P z).coeff j))
    (p0 : P 0 ≠ 0) (ab : ∀ t, Differentiable ℂ (B t))
    (row : ∀ t z, phaseMean (sweep J (0,a) 1) u 0 (z • ℓ) t = (P z).eval (t:ℂ) * B t z) :
    ∀ z, P z ≠ 0 ∧ (P z).natDegree = (P 0).natDegree := by
  have dom : Body (Prod.fst '' sweep J (0,a) 1) := by rwa [sweep_base]
  refine degree_of_no_cancellation dom (sweep_compact k _ _) (sweep_compact kt _ _)
    (all.swept a) (plus.swept a) (minus.swept a) ?_ deg coef p0 ab row
  exact fun z => no_transverse_cancellation base k v dim hy full kt vt o two area all plus minus
    (w := z • ℓ) (fun x hx => by simp [axis x hx])

end Matheron.Boundary
