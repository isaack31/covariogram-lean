import PoleAverage

/-! Recover the smoothed counts from the logarithms of the ordered
zeros. All statements on a circle use the actual radius at that date. -/
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section
namespace Matheron.Contact

/-- N counts zeros in the closed disk of radius exp t, with multiplicity.
The relation is only imposed on slopes with genuine finite logarithms. -/
structure PoleModel (N : ℂ → ℝ → ℝ) where
  ν : ℕ → Measure (ℂ ⊕ Unit)
  a : ℕ → ℝ
  mass : ∀ k, ν k univ = (k : ℝ≥0∞)
  rank : ∀ z, regularSlope ν z → ∀ (k : ℕ) (s : ℝ),
    poleValue ν a z k - poleValue ν a z (k+1) ≤ s ↔ (k:ℝ)+1 ≤ N z s

def LocallyBoundedCount (N : ℂ → ℝ → ℝ) : Prop :=
  ∀ D t : ℝ, ∃ B : ℝ, ∀ z, ‖z‖ ≤ D → N z t ≤ B

variable {N : ℂ → ℝ → ℝ} (P : PoleModel N) {ε : ℝ}

def radiusAt (ε t : ℝ) := ε * Real.exp (-t)

def PoleModel.mean (ε : ℝ) (z : ℂ) (t : ℝ) (k : ℕ) :=
  P.a k + ∫ w, poleKernel z (radiusAt ε t) w ∂(P.ν k)

def PoleModel.count (ε : ℝ) (z : ℂ) (t : ℝ) := firstAbove (P.mean ε z t) t

def circleCount (N : ℂ → ℝ → ℝ) (ε : ℝ) (z : ℂ) (t : ℝ) (q : ℕ) : Prop :=
  ∀ᵐ θ ∂angleLaw, N (circleMap z (radiusAt ε t) θ) t = (q:ℝ)

private theorem average_bound {f : ℝ → ℝ} (i : Integrable f angleLaw)
    {t : ℝ} (lo : ∀ᵐ θ ∂angleLaw, t < f θ) : t < ∫ θ, f θ ∂angleLaw := by
  let g := fun θ => f θ - t
  have pos : ∀ᵐ θ ∂angleLaw, 0 < g θ := lo.mono fun _ h => sub_pos.mpr h
  have int : Integrable g angleLaw := i.sub (integrable_const t)
  have h : 0 < ∫ θ, g θ ∂angleLaw := by
    refine (integral_pos_iff_support_of_nonneg_ae (pos.mono fun _ h => h.le) int).mpr ?_
    by_contra! h
    obtain ⟨θ,hθ,hz⟩ := (pos.and (measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp h))).exists
    exact hz hθ.ne'
  unfold g at h
  rwa [integral_sub i (integrable_const t),integral_const,
    show angleLaw.real univ = 1 by simp [Measure.real],one_smul,sub_pos] at h

theorem PoleModel.difference (he : 0 < ε) (z : ℂ) (t : ℝ) (k : ℕ) :
    ∃ f : ℝ → ℝ, Integrable f angleLaw ∧
      P.mean ε z t k - P.mean ε z t (k+1) = ∫ θ, f θ ∂angleLaw ∧
      ∀ᵐ θ ∂angleLaw, ∀ s : ℝ, f θ ≤ s ↔ (k:ℝ)+1 ≤ N (circleMap z (radiusAt ε t) θ) s := by
  let r := radiusAt ε t
  have pr : 0 < r := mul_pos he (Real.exp_pos _)
  let p (j : ℕ) (θ : ℝ) := poleValue P.ν P.a (circleMap z r θ) j
  have single (j : ℕ) : Integrable (p j) angleLaw ∧ P.mean ε z t j = ∫ θ, p j θ ∂angleLaw := by
    have := mean_poleValue P.ν P.mass P.a pr z 0 j
    simpa only [Nat.cast_zero,neg_zero,Real.exp_zero,mul_one,potential,p,mean,r] using this
  refine ⟨fun θ => p k θ - p (k+1) θ,(single k).1.sub (single (k+1)).1,?_,?_⟩
  · rw [integral_sub (single k).1 (single (k+1)).1,(single k).2,(single (k+1)).2]
  · filter_upwards [circle_regular P.ν P.mass z pr] with θ h
    exact P.rank _ h k

theorem PoleModel.ordered (he : 0 < ε) (z : ℂ) (t : ℝ) :
    Monotone (fun k : ℕ => P.mean ε z t k - P.mean ε z t (k+1)) := by
  intro i j ij
  obtain ⟨f,fi,fe,hf⟩ := P.difference he z t i
  obtain ⟨g,gi,ge,hg⟩ := P.difference he z t j
  dsimp only
  rw [fe,ge]
  apply integral_mono_ae fi gi
  filter_upwards [hf,hg] with θ a b
  exact (a (g θ)).mpr ((add_le_add (Nat.cast_le.mpr ij) le_rfl).trans ((b _).mp le_rfl))

theorem PoleModel.uniform_crossing (bd : LocallyBoundedCount N) (he : 0 < ε) (D t : ℝ) :
    ∃ k : ℕ, ∀ z : ℂ, ‖z‖ ≤ D →
      t < P.mean ε z t k - P.mean ε z t (k+1) := by
  obtain ⟨B,hB⟩ := bd (radiusAt ε t + D) t
  obtain ⟨k,hk⟩ := exists_nat_gt B
  refine ⟨k,fun z hz => ?_⟩
  obtain ⟨f,i,e,law⟩ := P.difference he z t k
  rw [e]
  apply average_bound i
  filter_upwards [law] with θ h
  apply lt_of_not_ge
  intro low
  have bound : ‖circleMap z (radiusAt ε t) θ‖ ≤ radiusAt ε t + D := by
    have eq := mem_sphere.mp (circleMap_mem_sphere z (mul_pos he (Real.exp_pos (-t))).le θ)
    rw [← dist_zero_right]
    exact (dist_triangle _ z _).trans (add_le_add eq.le (by rwa [dist_zero_right]))
  have lt := ((h t).mp low).trans (hB _ bound)
  linarith

theorem PoleModel.cut (bd : LocallyBoundedCount N) (he : 0 < ε) (z : ℂ) (t : ℝ) :
    Threshold (P.mean ε z t) t (P.count ε z t) := by
  obtain ⟨k,h⟩ := P.uniform_crossing bd he ‖z‖ t
  exact firstAbove_cut ⟨P.ordered he z t,k,h z le_rfl⟩

theorem PoleModel.count_eq (bd : LocallyBoundedCount N) (he : 0 < ε)
    {z : ℂ} {t : ℝ} {q : ℕ} (same : circleCount N ε z t q) : P.count ε z t = q := by
  have eq (k : ℕ) : k+1 ≤ P.count ε z t ↔ k+1 ≤ q := by
    rw [← P.cut bd he z t k]
    obtain ⟨f,i,e,law⟩ := P.difference he z t k
    rw [e]
    constructor
    · intro h
      by_contra bad
      refine h.not_gt (average_bound i ?_)
      filter_upwards [same,law] with θ val rank
      refine lt_of_not_ge fun le => bad ?_
      have c := (rank t).mp le
      rw [val] at c
      exact_mod_cast c
    · intro h
      have l : f ≤ᵐ[angleLaw] fun _ => t := by
        filter_upwards [same,law] with θ val rank
        apply (rank t).mpr
        rw [val]
        exact_mod_cast h
      simpa only [integral_const,show angleLaw.real univ = 1 by simp [Measure.real],one_smul]
        using integral_mono_ae i (integrable_const t) l
  have h := eq q
  have j := eq (P.count ε z t)
  omega

end Matheron.Contact
