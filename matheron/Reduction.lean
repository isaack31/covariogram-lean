import Widths
import Radius
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! Reduction to analytic data. In this interface the potentials are normalized
at a common sequence of scales. We do not assume convergence for every scale.
The comparison of the odd parts, the signs, contacts and metric inequality
will be conclusions rather than fields of the analytic input. -/

variable {K L : Set E}

/-- A common sequence of differentiable functions, with gradients in K−c.
Only the values at zero and the unit sphere need limits. -/
def PotentialLimit (K : Set E) (c : E) (a : C(E, ℝ)) : Prop :=
  ∃ (φ : ℕ → E → ℝ) (D : ℕ → E → E),
    (∀ n x, D n x ∈ K) ∧
    (∀ n x, HasFDerivAt (φ n) (innerSL ℝ (D n x - c)) x) ∧
    (∀ n, φ n 0 = 0) ∧
    ∀ u, ‖u‖ = 1 → Tendsto (fun n => φ n u) atTop (𝓝 (a u))

theorem segment_bound (hK : Body K) {c : E} (φ : E → ℝ) (D : E → E)
    (inside : ∀ x, D x ∈ K) (deriv : ∀ x, HasFDerivAt φ (innerSL ℝ (D x - c)) x)
    (u v : E) : φ u - φ (-v) ≤ hK.support c (u + v) := by
  let line := fun t : ℝ => -v + t • (u + v)
  let slope := fun t : ℝ => ⟪D (line t) - c, u + v⟫
  have hd (t : ℝ) : HasDerivAt (φ ∘ line) (slope t) t := by
    have hl : HasDerivAt line (u + v) t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (u + v)).const_add (-v))
    exact (deriv (line t)).comp_hasDerivAt t hl
  have ct : Continuous (φ ∘ line) :=
    continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨t, _, he⟩ := exists_hasDerivAt_eq_slope (φ ∘ line) slope
    (show (0 : ℝ) < 1 by norm_num) ct.continuousOn (fun s _ => hd s)
  have hl : line 1 = u := by simp [line, add_comm u]
  have hl0 : line 0 = -v := by simp [line]
  rw [Function.comp_apply, Function.comp_apply, hl, hl0, sub_zero, div_one] at he
  change φ u - φ (-v) ≤ supportValue K c (u + v)
  rw [← he]
  exact (real_inner_comm _ _).le.trans (hK.le_support c _ (inside (line t)))

theorem bound_of_potentials (hK : Body K) {c : E} {a : C(E, ℝ)}
    (lim : PotentialLimit K c a) :
    (∀ u, ‖u‖ = 1 → -hK.support c (-u) ≤ a u ∧ a u ≤ hK.support c u) ∧
    (∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → a u - a (-v) ≤ hK.support c (u+v)) := by
  obtain ⟨φ, D, inside, deriv, zero, conv⟩ := lim
  have seg (n : ℕ) := segment_bound hK (φ n) (D n) (inside n) (deriv n)
  constructor
  · intro u hu
    constructor
    · apply ge_of_tendsto (conv u hu)
      apply Eventually.of_forall
      intro n
      have l := seg n 0 (-u)
      rw [zero, neg_neg, zero_add] at l
      linarith
    · apply le_of_tendsto (conv u hu)
      apply Eventually.of_forall
      intro n
      simpa only [neg_zero, zero, sub_zero, add_zero] using seg n u 0
  · intro u v hu hv
    exact le_of_tendsto ((conv u hu).sub (conv (-v) (by simpa using hv)))
      (Eventually.of_forall fun n => seg n u v)

omit [InnerProductSpace ℝ E] in
private theorem profile_ct (p τ : C(E, ℝ)) : Continuous (profile p τ) := by
  unfold profile
  exact ((p.continuous.sub (p.continuous.comp continuous_neg)).add
    (τ.continuous.mul (p.continuous.add (p.continuous.comp continuous_neg)))).div_const _

def asProfile (p τ : C(E, ℝ)) : C(E, ℝ) := ⟨_, profile_ct p τ⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Equality of the even parts of the two measures. -/
def EvenTests (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] : Prop :=
  ∀ f : C(E, ℝ), (∀ u, ‖u‖ = 1 → f (-u) = f u) → areaTest μ f = areaTest ν f

/-- The odd-test identity (5.1) with p the support function of the opposite body. -/
def OddTests (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (p τ : C(E, ℝ)) : Prop :=
  ∀ ψ : C(E, ℝ), Antisymmetric ψ →
    areaTest μ (ψ * asProfile p τ) = areaTest ν (ψ * p)

private theorem test_congr (μ : Measure E) [IsFiniteMeasure μ] {a b : C(E, ℝ)}
    (h : ∀ u, ‖u‖ = 1 → a u = b u) : areaTest μ a = areaTest μ b := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet] with u hu
  exact h u (by simpa [mem_sphere] using hu)

/-- Divide the odd part by the width. The positive cutoff only affects
the extension off the sphere. It is necessary at the zero vector. -/
theorem transfer_of_tests {p τ : C(E, ℝ)} {r : ℝ} (hr : 0 < r)
    (wide : ∀ u, ‖u‖ = 1 → r ≤ p u + p (-u))
    (ev : EvenTests μ ν) (odd : OddTests μ ν p τ) (f : C(E, ℝ)) :
    areaTest ν f = areaTest μ (mix τ f) := by
  let ψ : C(E, ℝ) :=
    ⟨fun u => (f u - f (-u)) / max (p u + p (-u)) r,
      (f.continuous.sub (f.continuous.comp continuous_neg)).div
        ((p.continuous.add (p.continuous.comp continuous_neg)).max continuous_const)
        (fun _ => (hr.trans_le (le_max_right _ _)).ne')⟩
  have anti : Antisymmetric ψ := by
    intro u
    simp only [ψ, ContinuousMap.coe_mk, neg_neg, add_comm (p (-u)) (p u)]
    rw [← neg_div, neg_sub]
  have eq (u : E) (hu : ‖u‖ = 1) : ψ u * (p u + p (-u)) = f u - f (-u) := by
    simp only [ψ, ContinuousMap.coe_mk, max_eq_left (wide u hu)]
    exact div_mul_cancel₀ _ (hr.trans_le (wide u hu)).ne'
  have same := ev (f - ψ * p) (by
    intro u hu
    simp only [ContinuousMap.sub_apply, ContinuousMap.mul_apply, anti u]
    linarith only [eq u hu])
  have replace : areaTest μ (mix τ f) =
      areaTest μ (f - ψ * p + ψ * asProfile p τ) := by
    apply test_congr
    intro u hu
    simp only [mix_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.mul_apply]
    change _ = _ + ψ u * profile p τ u
    unfold profile
    have h := eq u hu
    linarith only [h, congrArg (fun z => τ u * z) h]
  rw [replace, map_add, same, odd ψ anti, map_sub, sub_add_cancel]

/-- The two mean identities with the same even correction b to the support
functions. The profile, its range and all contact data are derived downstream. -/
def BoundaryMoments (hK : Body K) (hL : Body L) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (c d : E) : Prop :=
  ∃ b : C(E, ℝ), (∀ u, b (-u) = b u) ∧
    (∀ ψ : C(E, ℝ), Antisymmetric ψ →
      areaTest μ (ψ * (hL.support d + b)) = areaTest ν (ψ * hL.support d)) ∧
    (∀ ψ : C(E, ℝ), Antisymmetric ψ →
      areaTest ν (ψ * (hK.support c + b)) = areaTest μ (ψ * hK.support c)) ∧
    PotentialLimit K c (hK.support c + b)

/-- Data at one chosen pair of centres, including the even tests recovered below. -/
def BoundaryData (hK : Body K) (hL : Body L) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (c d : E) : Prop :=
  EvenTests μ ν ∧ BoundaryMoments hK hL μ ν c d

def coordinate (v : E) : C(E, ℝ) :=
  ⟨fun u => ⟪u, v⟫, continuous_id.inner continuous_const⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Body.support_shift (hK : Body K) (t : ℝ) (v : E) :
    hK.support (t • v) = hK.support 0 - t • coordinate v := by
  ext u
  change supportValue K (t • v) u = supportValue K 0 u - t * ⟪u, v⟫
  rw [hK.support_recenter, real_inner_smul_right]

/-- The correction can depend on the displacement. Its integral against
a fixed test stays bounded because the limiting gradients lie in K. -/
private theorem test_coordinate (hK : Body K) (hL : Body L)
    (raw : ∀ d, BoundaryMoments hK hL μ ν 0 d)
    (ψ : C(E, ℝ)) (anti : Antisymmetric ψ) (v : E) :
    areaTest μ (ψ * coordinate v) = areaTest ν (ψ * coordinate v) := by
  let p := hK.support 0
  let q := hL.support 0
  let major : C(E, ℝ) := ⟨fun u => |ψ u|, ψ.continuous.abs⟩ * (p + reflect p)
  let a := areaTest μ (ψ * coordinate v) - areaTest ν (ψ * coordinate v)
  let m := areaTest μ (ψ * q) - areaTest ν (ψ * q) + areaTest μ major
  have upper (t : ℝ) : t * a ≤ m := by
    obtain ⟨b, _, left, _, pot⟩ := raw (t • v)
    have bound : areaTest μ (ψ * b) ≤ areaTest μ major := by
      apply area_mono
      intro u hu
      obtain ⟨lo, hi⟩ := (bound_of_potentials hK pot).1 u (by simpa [mem_sphere] using hu)
      change -p (-u) ≤ p u + b u at lo
      change p u + b u ≤ p u at hi
      change ψ u * b u ≤ |ψ u| * (p u + p (-u))
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr (by constructor <;> linarith)) (abs_nonneg _)
    have h := left ψ anti
    rw [hL.support_shift, mul_add, mul_sub, mul_smul_comm, map_add, map_sub, map_smul,
      map_sub, map_smul, smul_eq_mul, smul_eq_mul] at h
    dsimp only [a, m, q]
    linarith
  by_contra ne
  have nz : a ≠ 0 := sub_ne_zero.mpr ne
  have h := upper ((m+1)/a)
  rw [div_mul_cancel₀ _ nz] at h
  linarith

/-- Odd moments for arbitrary displacements force all even tests.
Write the even part of f on the unit sphere as a sum of products of
odd functions using the squares of the orthonormal coordinates. -/
theorem evenTests_of_moments (hK : Body K) (hL : Body L)
    (raw : ∀ d, BoundaryMoments hK hL μ ν 0 d) : EvenTests μ ν := by
  intro f hf
  let B := stdOrthonormalBasis ℝ E
  let g : C(E, ℝ) := (2 : ℝ)⁻¹ • (f + reflect f)
  let ψ := fun i => g * coordinate (B i)
  have odd (i) : Antisymmetric (ψ i) := by
    intro u
    change ((2 : ℝ)⁻¹ * (f (-u) + f (- -u))) * ⟪-u, B i⟫ =
      -((2 : ℝ)⁻¹ * (f u + f (-u)) * ⟪u, B i⟫)
    rw [neg_neg, inner_neg_left, add_comm (f (-u)), mul_neg]
  let F := ∑ i, ψ i * coordinate (B i)
  have decomp (u : E) (hu : ‖u‖ = 1) : F u = f u := by
    have hg : g u = f u := by
      change (2 : ℝ)⁻¹ * (f u + f (-u)) = f u
      rw [hf u hu]
      ring
    calc
      F u = f u * ∑ i, ⟪u, B i⟫ * ⟪B i, u⟫ := by
        unfold F
        rw [ContinuousMap.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change g u * ⟪u, B i⟫ * ⟪u, B i⟫ = _
        rw [hg, mul_assoc, real_inner_comm (B i) u]
      _ = f u := by rw [B.sum_inner_mul_inner, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  rw [test_congr μ (a := f) (b := F) (fun u hu => (decomp u hu).symm), test_congr ν (a := f) (b := F) (fun u hu => (decomp u hu).symm)]
  unfold F
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => test_coordinate hK hL raw (ψ i) (odd i) (B i)

/-- Two strict tests supplied by Minkowski's first inequality,
including its equality case, for bodies of equal volume. -/
def StrictTests (hK : Body K) (L : Set E) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : Prop :=
  volume K = volume L → ¬ Equivalent K L → ∀ c : E,
    areaTest μ (hK.support c) < areaTest ν (hK.support c) ∧
    areaTest μ (hK.support c) < areaTest ν (reflect (hK.support c))

variable [Nontrivial E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem width_pos (hK : Body K) {c : E} (hc : closedBall c (inradius K) ⊆ K)
    (u : E) (hu : ‖u‖ = 1) : inradius K ≤ hK.support c u + hK.support c (-u) := by
  have hp := hK.inball.1
  have hup := hK.inball_support hp.le hc hu
  have hum := hK.inball_support hp.le hc (show ‖-u‖ = 1 by simpa using hu)
  exact hup.trans (le_add_of_nonneg_right (hp.le.trans hum))

/-- Construct the common multiplier from the limiting potentials. Dividing
by a truncated width extends it continuously off the unit sphere. -/
theorem profiles_of_data (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) {c d : E}
    (hc : closedBall c (inradius K) ⊆ K) (hd : closedBall d (inradius L) ⊆ L)
    (raw : BoundaryData hK hL μ ν c d) :
    ∃ τ : C(E, ℝ), Comparison μ ν τ ∧ ProfileBound (hK.support c) τ := by
  obtain ⟨ev, b, eb, m, n, pot⟩ := raw
  let p := hK.support c
  let q := hL.support d
  let w := fun u => p u + p (-u)
  have wp (u : E) (hu : ‖u‖ = 1) : inradius K ≤ w u := width_pos hK hc u hu
  have hp := hK.inball.1
  let τ : C(E, ℝ) := ⟨fun u => 1 + 2 * b u / max (w u) (inradius K),
    continuous_const.add ((continuous_const.mul b.continuous).div
      ((p.continuous.add (p.continuous.comp continuous_neg)).max continuous_const)
      (fun _ => (hp.trans_le (le_max_right _ _)).ne'))⟩
  have τ_apply (u : E) : τ u = 1 + 2 * b u / max (w u) (inradius K) := rfl
  have te (u : E) : τ (-u) = τ u := by
    simp only [τ_apply, w, neg_neg, eb, add_comm (p (-u)) (p u)]
  have et (u : E) (hu : ‖u‖ = 1) : τ u * w u = w u + 2 * b u := by
    rw [τ_apply, max_eq_left (wp u hu)]
    rw [add_mul, one_mul, div_mul_cancel₀ _ (hp.trans_le (wp u hu)).ne']
  have pa (u : E) (hu : ‖u‖ = 1) : profile p τ u = (p+b) u := by
    have e := et u hu
    unfold w at e
    rw [profile, ContinuousMap.add_apply]
    linarith only [e]
  have qa (u : E) (hu : ‖u‖ = 1) : profile q τ u = (q+b) u := by
    have e := et u hu
    rw [show w u = q u + q (-u) from widths_of_covariogram hK hL eq c d u] at e
    rw [profile, ContinuousMap.add_apply]
    linarith only [e]
  obtain ⟨inside, delta⟩ := bound_of_potentials hK pot
  have tb (u : E) (hu : ‖u‖ = 1) : |τ u| ≤ 1 := by
    have positive : 0 < w u := hp.trans_le (wp u hu)
    obtain ⟨lo, hi⟩ := inside u hu
    change -p (-u) ≤ p u + b u at lo
    change p u + b u ≤ p u at hi
    have e := et u hu
    apply abs_le.mpr
    constructor <;> apply (mul_le_mul_iff_left₀ positive).mp <;>
      dsimp [w] at * <;> linarith
  have oddK : OddTests μ ν q τ := by
    intro ψ hψ
    refine (test_congr μ (a := ψ * asProfile q τ) (b := ψ * (q+b)) ?_).trans (m ψ hψ)
    intro u hu
    exact congrArg (fun r => ψ u * r) (qa u hu)
  have oddL : OddTests ν μ p τ := by
    intro ψ hψ
    refine (test_congr ν (a := ψ * asProfile p τ) (b := ψ * (p+b)) ?_).trans (n ψ hψ)
    intro u hu
    exact congrArg (fun r => ψ u * r) (pa u hu)
  have rev : EvenTests ν μ := fun f hf => (ev f hf).symm
  refine ⟨τ, ⟨te, tb, transfer_of_tests hL.inball.1 (width_pos hL hd) ev oddK,
    transfer_of_tests hp (width_pos hK hc) rev oddL⟩, ?_⟩
  intro u v hu hv
  change profile p τ u - profile p τ (-v) ≤ p (u + v)
  rw [pa u hu, pa (-v) (by simpa using hv)]
  exact delta u v hu hv

/-- The analytic data for a fixed pair. The two measures
must work simultaneously for both orderings and every pair of centres. -/
def AnalyticBridge (hK : Body K) (hL : Body L) : Prop :=
  covariogram K = covariogram L →
    ∃ (μ ν : Measure E) (_ : IsFiniteMeasure μ) (_ : IsFiniteMeasure ν),
      StrictTests hK L μ ν ∧ ∀ c d, BoundaryMoments hK hL μ ν c d

theorem rectangle_of_bridge (hK : Body K) (hL : Body L) (bridge : AnalyticBridge hK hL)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L) :
    ∃ u v, SupportRectangle K (inradius K) u v := by
  obtain ⟨μ, ν, hm, hn, strict, data⟩ := bridge eq
  have vol : volume K = volume L := by simpa using congrFun eq 0
  obtain ⟨pos, c, hc⟩ := hK.inball
  obtain ⟨_, d, hd⟩ := hL.inball
  obtain ⟨τ, comp, hb⟩ := profiles_of_data hK hL eq hc hd
    ⟨evenTests_of_moments hK hL (data 0), data c d⟩
  obtain ⟨d₁, d₂⟩ := strict vol bad c
  exact hK.rectangle_of_comparison pos.le hc comp hb d₁ d₂

theorem diameter_of_bridge (hK : Body K) (hL : Body L) (bridge : AnalyticBridge hK hL)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L) :
    2 * Real.sqrt 2 * inradius K < diam K := by
  obtain ⟨_, _, s⟩ := rectangle_of_bridge hK hL bridge eq bad
  exact s.diameter_gt hK hK.inball.1.le

theorem uniqueness_of_bridge (hK : Body K) (hL : Body L) (bridge : AnalyticBridge hK hL)
    (eq : covariogram K = covariogram L) (bound : diam K ≤ 2 * Real.sqrt 2 * inradius K) :
    Equivalent K L := by
  by_contra bad
  exact bound.not_gt (diameter_of_bridge hK hL bridge eq bad)

end Matheron
