import Compactness
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K L : Set E}

/-! From the unscaled potentials to the boundary moments. In the notation
of the paper, the potential indexed here by its gradient body K is ζ_L. -/

/-- For t = 1/ω take the normalized potential, then recenter by c. -/
def rescale (ζ : C(E, ℝ)) (c : E) (t : ℝ) : C(E, ℝ) :=
  ⟨fun u => t⁻¹ * (ζ (t • u) - ζ 0) - ⟪c, u⟫,
    (continuous_const.mul ((ζ.continuous.comp (continuous_const.smul continuous_id)).sub
      continuous_const)).sub (innerSL ℝ c).continuous⟩

def GradientIn (K : Set E) (ζ : C(E, ℝ)) : Prop :=
  ∃ D : E → E, (∀ x, D x ∈ K) ∧ ∀ x, HasFDerivAt ζ (innerSL ℝ (D x)) x

theorem GradientIn.rescale {ζ : C(E, ℝ)} (h : GradientIn K ζ) (c : E)
    {t : ℕ → ℝ} (pos : ∀ n, 0 < t n) :
    PotentialFamily K c (fun n => Matheron.rescale ζ c (t n)) := by
  obtain ⟨D, inside, deriv⟩ := h
  constructor
  · refine ⟨fun n x => D (t n • x), fun _ _ => inside _, ?_⟩
    intro n x
    let T := t n • ContinuousLinearMap.id ℝ E
    have chain := ((deriv (T x)).comp x (T.hasFDerivAt)).sub_const (ζ 0)
    have h' := (chain.const_smul (t n)⁻¹).sub (innerSL ℝ c).hasFDerivAt
    have e : (t n)⁻¹ • (innerSL ℝ (D (T x))).comp T - innerSL ℝ c =
        innerSL ℝ (D (t n • x) - c) := by
      ext y
      change (t n)⁻¹ * ⟪D (t n • x), t n • y⟫ - ⟪c, y⟫ = ⟪D (t n • x) - c, y⟫
      rw [inner_sub_left, inner_smul_right, inv_mul_cancel_left₀ (pos n).ne']
    rw [e] at h'
    exact h'
  · intro n
    change (t n)⁻¹ * (ζ (t n • (0 : E)) - ζ 0) - ⟪c, (0 : E)⟫ = 0
    simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- At each finite scale the excess over the normalized log transform
is the same for both bodies. No convergence of this excess is assumed. -/
private theorem rescale_difference (hK : Body K) (ζ : C(E, ℝ)) (χ : E → ℝ)
    (id : ∀ x, ζ x = Real.log (laplace K x) + χ x) (c u : E) :
    Tendsto (fun t : ℝ => rescale ζ c t u - t⁻¹ * (χ (t • u) - χ 0)) atTop
      (𝓝 (hK.support c u)) := by
  have loss : Tendsto (fun t : ℝ => Real.log (laplace K 0) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have sh : hK.support c u = hK.support 0 u - ⟪c, u⟫ := by
    have h := hK.support_shift 1 c
    rw [one_smul, one_smul] at h
    rw [h, real_inner_comm]
    rfl
  rw [sh]
  have lim := ((hK.laplace_limit u).sub loss).sub_const ⟪c, u⟫
  rw [sub_zero] at lim
  apply lim.congr'
  filter_upwards with t
  change _ = t⁻¹ * (ζ (t • u) - ζ 0) - ⟪c, u⟫ - _
  rw [id, id, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Odd boundary limits before extracting any subsequence. Here μ belongs
to the gradient body K, and ν to its covariogram partner. -/
def ExitTests (hK : Body K) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ζ : C(E, ℝ)) : Prop :=
  ∀ c : E, ∀ ψ : C(E, ℝ), Antisymmetric ψ →
    Tendsto (fun t : ℝ => areaTest ν (ψ * rescale ζ c t)) atTop (𝓝 (areaTest μ (ψ * hK.support c)))

/-- The factor and boundary-layer inputs, expressed before passage to a
limit of functions. The gradient body labels are reversed from ζ_M. -/
def FactorData (hK : Body K) (hL : Body L) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : Prop :=
  ∃ (ζ ξ : C(E, ℝ)) (χ : E → ℝ), (∀ x, χ (-x) = χ x) ∧
    (∀ x, ζ x = Real.log (laplace K x) + χ x) ∧
    (∀ x, ξ x = Real.log (laplace L x) + χ x) ∧
    GradientIn K ζ ∧ GradientIn L ξ ∧ ExitTests hK μ ν ζ ∧ ExitTests hL ν μ ξ


/-- Only one Arzelà–Ascoli extraction is needed. The Laplace principle
transports that subsequence to the other body and proves evenness of
the common correction on the unit sphere. -/
theorem moments_of_factors (hK : Body K) (hL : Body L)
    (data : FactorData hK hL μ ν) (c d : E) : BoundaryMoments hK hL μ ν c d := by
  obtain ⟨ζ, ξ, χ, even, ek, el, gk, gl, tk, tl⟩ := data
  let t : ℕ → ℝ := fun n => (n : ℝ) + 1
  have pos (n) : 0 < t n := by unfold t; positivity
  have top : Tendsto t atTop atTop := by
    exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have pk := gk.rescale c pos
  have pl := gl.rescale d pos
  obtain ⟨a, k, mono, conv⟩ := pk.subsequence hK
  have top' := top.comp mono.tendsto_atTop
  let r := a - hK.support c
  let b : C(E, ℝ) := (2 : ℝ)⁻¹ • (r + reflect r)
  let e (n : ℕ) (u : E) := (t (k n))⁻¹ * (χ (t (k n) • u) - χ 0)
  have excess (u : E) (hu : ‖u‖ = 1) : Tendsto (fun n => e n u) atTop (𝓝 (r u)) := by
    have h := (conv u hu).sub ((rescale_difference hK ζ χ ek c u).comp top')
    apply h.congr'
    filter_upwards with n
    exact sub_sub_cancel _ _
  have eb (u : E) : b (-u) = b u := by
    change (2 : ℝ)⁻¹ * (r (-u) + r (- -u)) = (2 : ℝ)⁻¹ * (r u + r (-u))
    rw [neg_neg, add_comm (r (-u))]
  have br (u : E) (hu : ‖u‖ = 1) : b u = r u := by
    have h : r (-u) = r u := by
      apply tendsto_nhds_unique (excess (-u) (by simpa using hu))
      apply (excess u hu).congr'
      filter_upwards with n
      simp only [e, smul_neg, even]
    change (2 : ℝ)⁻¹ * (r u + r (-u)) = r u
    rw [h]
    ring
  have ck (u : E) (hu : ‖u‖ = 1) :
      Tendsto (fun n => rescale ζ c (t (k n)) u) atTop (𝓝 ((hK.support c + b) u)) := by
    rw [ContinuousMap.add_apply, br u hu, show r u = a u - hK.support c u from rfl,
      add_sub_cancel]
    exact conv u hu
  have cl (u : E) (hu : ‖u‖ = 1) :
      Tendsto (fun n => rescale ξ d (t (k n)) u) atTop (𝓝 ((hL.support d + b) u)) := by
    rw [ContinuousMap.add_apply, br u hu]
    apply (((rescale_difference hL ξ χ el d u).comp top').add (excess u hu)).congr'
    filter_upwards with n
    exact sub_add_cancel _ _
  refine ⟨b, eb, ?_, ?_, ?_⟩
  · intro ψ odd
    exact tendsto_nhds_unique (pl.integrals hL (k := k) cl μ ψ) ((tl d ψ odd).comp top')
  · intro ψ odd
    exact tendsto_nhds_unique (pk.integrals hK (k := k) ck ν ψ) ((tk c ψ odd).comp top')
  · obtain ⟨D, inside, deriv⟩ := pk.gradients
    exact ⟨fun n => rescale ζ c (t (k n)), fun n => D (k n), fun n => inside (k n),
      fun n => deriv (k n), fun n => pk.zero (k n), ck⟩

end Matheron
