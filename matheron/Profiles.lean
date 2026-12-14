import Bodies
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E]

/-! A continuous profile acting on spherical tests. All integrals use
actual finite Borel measures. The two comparison identities and the two
strict inequalities below are inputs, not consequences of the definitions. -/

def reflect (f : C(E, ℝ)) : C(E, ℝ) :=
  ⟨fun x => f (-x), f.continuous.comp continuous_neg⟩

@[simp] theorem reflect_apply (f : C(E, ℝ)) (x : E) : reflect f x = f (-x) := rfl

/-- On the odd part multiply by τ, leaving the even part unchanged. -/
def mix (τ f : C(E, ℝ)) : C(E, ℝ) :=
  (2 : ℝ)⁻¹ • (f + reflect f + τ * (f - reflect f))

theorem mix_apply (τ f : C(E, ℝ)) (x : E) :
    mix τ f x = (f x + f (-x) + τ x * (f x - f (-x))) / 2 := by
  simp [mix, smul_eq_mul]
  ring

def Antisymmetric (f : C(E, ℝ)) : Prop := ∀ x, f (-x) = -f x

theorem mix_odd {τ f : C(E, ℝ)} (hf : Antisymmetric f) : mix τ f = τ * f := by
  ext x
  rw [mix_apply, hf x, ContinuousMap.mul_apply]
  ring

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem sphere_integrable (μ : Measure E) [IsFiniteMeasure μ] (f : C(E, ℝ)) :
    Integrable f (μ.restrict (sphere 0 1)) := by
  obtain ⟨b, hb⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    f.continuous.continuousOn
  exact (integrable_const b).mono' f.continuous.aestronglyMeasurable
    ((ae_restrict_mem isClosed_sphere.measurableSet).mono hb)

/-- Integrate a test against the restriction of μ to the unit sphere. -/
def areaTest (μ : Measure E) [IsFiniteMeasure μ] : C(E, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ u in sphere (0 : E) 1, f u ∂μ
  map_add' f g := integral_add (sphere_integrable μ f) (sphere_integrable μ g)
  map_smul' c f := integral_smul c f

theorem area_mono (μ : Measure E) [IsFiniteMeasure μ] {f g : C(E, ℝ)}
    (hle : ∀ u ∈ sphere (0 : E) 1, f u ≤ g u) : areaTest μ f ≤ areaTest μ g :=
  integral_mono_ae (sphere_integrable μ f) (sphere_integrable μ g)
    ((ae_restrict_mem isClosed_sphere.measurableSet).mono hle)

variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {τ : C(E, ℝ)}

/-- This is the comparison of the even and odd parts before restricting to signs. -/
structure Comparison (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (τ : C(E, ℝ)) : Prop where
  even : ∀ u, τ (-u) = τ u
  bound : ∀ u, ‖u‖ = 1 → |τ u| ≤ 1
  forward : ∀ f, areaTest ν f = areaTest μ (mix τ f)
  backward : ∀ f, areaTest μ f = areaTest ν (mix τ f)

private theorem iterate_test (h : Comparison μ ν τ) {f : C(E, ℝ)}
    (hf : Antisymmetric f) (n : ℕ) :
    areaTest μ ((τ ^ 2) ^ n * f) = areaTest μ f := by
  induction n with
  | zero => simp
  | succ n ih =>
    let g := (τ ^ 2) ^ n * f
    have hg : Antisymmetric g := by
      intro x
      simp only [g, ContinuousMap.mul_apply, ContinuousMap.pow_apply, hf x, h.even, mul_neg]
    have htg : Antisymmetric (τ * g) := by
      intro x
      simp only [ContinuousMap.mul_apply, h.even, hg x, mul_neg]
    have eq : areaTest μ g = areaTest μ (τ * (τ * g)) := by
      rw [h.backward g, mix_odd hg, h.forward (τ * g), mix_odd htg]
    rw [← ih, show (τ ^ 2) ^ (n + 1) * f = τ * (τ * g) from by dsimp [g]; ring]
    exact eq.symm

/-- Iteration multiplies an odd test by powers of τ² without changing
its integral. In the limit only the two extreme levels contribute. -/
theorem Comparison.localize (h : Comparison μ ν τ) {f : C(E, ℝ)}
    (hf : Antisymmetric f) :
    areaTest μ f = ∫ u in sphere (0 : E) 1, (if τ u ^ 2 = 1 then f u else 0) ∂μ := by
  let g (n : ℕ) := (τ ^ 2) ^ n * f
  have bnd : ∀ᵐ u ∂μ.restrict (sphere (0 : E) 1), τ u ^ 2 ≤ 1 := by
    filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with u hu
    have b := h.bound u (by simpa [mem_sphere] using hu)
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) b 2
  have lim := tendsto_integral_of_dominated_convergence (F := fun n u => g n u)
    (f := fun u => if τ u ^ 2 = 1 then f u else 0) (fun u => ‖f u‖)
    (fun n => (g n).continuous.aestronglyMeasurable) (sphere_integrable μ f).norm
    (fun n => bnd.mono fun u hu => by
      simp only [g, ContinuousMap.mul_apply, ContinuousMap.pow_apply, norm_mul,
        Real.norm_of_nonneg (pow_nonneg (sq_nonneg _) n)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (sq_nonneg _) hu))
    (bnd.mono fun u hu => by
      simp only [g, ContinuousMap.mul_apply, ContinuousMap.pow_apply]
      split_ifs with e
      · simp [e]
      · have lt := lt_of_le_of_ne hu e
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) lt).mul_const (f u))
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr fun n => (iterate_test h hf n).symm) lim

theorem Comparison.extreme (h : Comparison μ ν τ) {f : C(E, ℝ)}
    (hf : Antisymmetric f) (pos : 0 < areaTest μ f) :
    ∃ u : E, ‖u‖ = 1 ∧ (τ u = 1 ∨ τ u = -1) ∧ 0 < f u := by
  by_contra no
  rw [h.localize hf] at pos
  apply pos.not_ge
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with u hu
  split_ifs with e
  · exact le_of_not_gt fun p => no ⟨u, by simpa [mem_sphere] using hu, sq_eq_one_iff.mp e, p⟩
  · exact le_rfl

/-- The two strict mixed-volume tests select opposite signs and a strict
support gap in each class. No regularity of either spherical measure is used. -/
theorem Comparison.directions (h : Comparison μ ν τ) (p : C(E, ℝ))
    (hK : areaTest μ p < areaTest ν p)
    (hNK : areaTest μ p < areaTest ν (reflect p)) :
    ∃ u v : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ τ u = 1 ∧ τ v = -1 ∧
        p u < p (-u) ∧ p v < p (-v) := by
  let f := mix τ (reflect p) - p
  let g := mix τ p - p
  have oddf : Antisymmetric f := by
    intro x
    simp only [f, ContinuousMap.sub_apply, mix_apply, reflect_apply, neg_neg, h.even]
    ring
  have oddg : Antisymmetric g := by
    intro x
    simp only [g, ContinuousMap.sub_apply, mix_apply, neg_neg, h.even]
    ring
  have pf : 0 < areaTest μ f := by
    dsimp [f]
    rw [map_sub, ← h.forward]
    exact sub_pos.mpr hNK
  have pg : 0 < areaTest μ g := by
    dsimp [g]
    rw [map_sub, ← h.forward]
    exact sub_pos.mpr hK
  obtain ⟨u, hu, su, fu⟩ := h.extreme oddf pf
  obtain ⟨v, hv, sv, gv⟩ := h.extreme oddg pg
  simp only [f, g, ContinuousMap.sub_apply, mix_apply, reflect_apply, neg_neg] at fu gv
  have up : τ u = 1 := su.resolve_right (by intro w; rw [w] at fu; linarith)
  have vn : τ v = -1 := sv.resolve_left (by intro w; rw [w] at gv; linarith)
  rw [up] at fu
  rw [vn] at gv
  exact ⟨u, v, hu, hv, up, vn, by linarith, by linarith⟩

end Matheron
