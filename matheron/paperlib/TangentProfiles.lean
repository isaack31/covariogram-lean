import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology

namespace Matheron.Contact

/-- On a connected path of simple product zeros, the vanishing factor
cannot change. The two functions are the factors evaluated on the path. -/
theorem follow_zero {T : Type*} [TopologicalSpace T] {S : Set T}
    (hs : IsPreconnected S) {f g : T → ℂ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (zero : ∀ t ∈ S, f t * g t = 0)
    (simple : ∀ t ∈ S, f t = 0 → g t ≠ 0)
    {a : T} (ha : a ∈ S) (hfa : f a = 0) : ∀ t ∈ S, f t = 0 := by
  intro b hb
  by_contra hfb
  have hgb := (mul_eq_zero.mp (zero b hb)).resolve_left hfb
  obtain ⟨t, ht, eq⟩ := hs.intermediate_value₂ ha hb hf.norm hg.norm
    (by rw [hfa, norm_zero]; exact norm_nonneg _)
    (by rw [hgb, norm_zero]; exact norm_nonneg _)
  change ‖f t‖ = ‖g t‖ at eq
  rcases mul_eq_zero.mp (zero t ht) with h | h
  · rw [h, norm_zero] at eq
    exact simple t ht h (norm_eq_zero.mp eq.symm)
  rw [h, norm_zero] at eq
  exact simple t ht (norm_eq_zero.mp eq) h

/-- Iterate the one-sided estimate for the square root of the amplitude
near a putative common zero. No differentiability or moment is assumed. -/
theorem contraction_bound {F : ℝ → ℝ} {a K x : ℝ} (ha : 0 < a) (hlt : a < 1)
    (hx : 0 < x) (hc : ContinuousAt F 0) (hz : F 0 = 0)
    (step : ∀ y ∈ Ioc 0 x, F y ≤ F (a * y) + K * y) :
    (1 - a) * F x ≤ K * x := by
  let G (y : ℝ) := (1 - a) * F y - K * y
  have bound (k : ℕ) : G x ≤ G (a ^ k * x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      apply ih.trans
      have hy : a ^ k * x ∈ Ioc 0 x :=
        ⟨mul_pos (pow_pos ha k) hx, mul_le_of_le_one_left hx.le (pow_le_one₀ ha.le hlt.le)⟩
      have h := mul_le_mul_of_nonneg_left (step _ hy) (sub_nonneg.mpr hlt.le)
      unfold G
      linarith only [h]
  have z : Tendsto (fun k : ℕ => a ^ k * x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le hlt).mul_const x
  have lim : ContinuousAt G 0 :=
    (continuousAt_const.mul hc).sub (continuousAt_const.mul continuousAt_id)
  have last : G x ≤ G 0 := ge_of_tendsto (lim.tendsto.comp z) (Eventually.of_forall bound)
  simpa [G, hz, sub_nonpos] using last

/-- Squared moduli of the quadratic terms at a resonance separate the
two frequencies even when motion of the weights creates an imaginary part. -/
theorem resonance_separation {a b m k : ℝ} (ha : 0 < a) (hab : a < b) (hm : 0 < m) :
    a ^ 4 * (m / 2) ^ 2 + a ^ 2 * k ^ 2 <
      b ^ 4 * (m / 2) ^ 2 + b ^ 2 * k ^ 2 := by
  have p := pow_lt_pow_left₀ hab ha.le (show 4 ≠ 0 by decide)
  have q := pow_lt_pow_left₀ hab ha.le (show 2 ≠ 0 by decide)
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right p (pow_pos (half_pos hm) 2))
    (mul_le_mul_of_nonneg_right q.le (sq_nonneg k))

open MeasureTheory

/-- Each transverse coordinate has a horizontal interval at every depth,
including the common point zero. Convexity of the planar slices makes
the integrated length itself concave. -/
theorem cap_concavity {V : Type*} [MeasurableSpace V] {μ : Measure V}
    {C : V → Set (ℝ × ℝ)} {lo hi : ℝ → V → ℝ}
    (conv : ∀ v, Convex ℝ (C v))
    (axis : ∀ v, ∀ s : ℝ, 0 < s → (0, s) ∈ C v)
    (slice : ∀ v, ∀ s : ℝ, 0 < s → ∀ u, (u, s) ∈ C v ↔ u ∈ Icc (lo s v) (hi s v))
    (int : ∀ s, 0 < s → Integrable (fun v => hi s v - lo s v) μ) :
    ConcaveOn ℝ (Ioi 0) (fun s => ∫ v, hi s v - lo s v ∂μ) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  have pos : 0 < a * x + b * y := convex_Ioi (𝕜 := ℝ) 0 hx hy ha hb hab
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((int x hx).const_mul a) ((int y hy).const_mul b)]
  refine integral_mono (((int x hx).const_mul a).add ((int y hy).const_mul b)) (int _ pos) ?_
  intro v
  have ends (s : ℝ) (hs : 0 < s) : (lo s v, s) ∈ C v ∧ (hi s v, s) ∈ C v := by
    have h := (slice v s hs 0).mp (axis v s hs)
    have le := h.1.trans h.2
    exact ⟨(slice v s hs _).mpr ⟨le_rfl, le⟩, (slice v s hs _).mpr ⟨le, le_rfl⟩⟩
  have lower := ((slice v _ pos (a * lo x v + b * lo y v)).mp
    (conv v (ends x hx).1 (ends y hy).1 ha hb hab)).1
  have upper := ((slice v _ pos (a * hi x v + b * hi y v)).mp
    (conv v (ends x hx).2 (ends y hy).2 ha hb hab)).2
  change a * (hi x v - lo x v) + b * (hi y v - lo y v) ≤
    hi (a * x + b * y) v - lo (a * x + b * y) v
  linarith only [lower, upper]

private theorem cap_zero_ae {κ : Measure ℝ} {z : ℂ} {m : ℝ}
    (hm : 0 ≤ m) (hr : 0 ≤ z.re)
    (support : ∀ᵐ s ∂κ, 0 ≤ s)
    (int : Integrable (fun s : ℝ => 1 - Complex.exp (-(s : ℂ) * z)) κ)
    (zero : z * m + (∫ s : ℝ, 1 - Complex.exp (-(s : ℂ) * z) ∂κ) = 0) :
    (fun s : ℝ => 1 - Complex.exp (-(s : ℂ) * z)) =ᵐ[κ] (fun _ => 0) := by
  let f (s : ℝ) := 1 - Complex.exp (-(s : ℂ) * z)
  have bound : ∀ᵐ s ∂κ, ‖1 - f s‖ ≤ 1 := by
    filter_upwards [support] with s hs
    rw [show 1 - f s = Complex.exp (-(s : ℂ) * z) by simp [f],
      Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hr
  have nn : ∀ᵐ s ∂κ, 0 ≤ (f s).re := by
    filter_upwards [bound] with s hs
    have h := (le_abs_self _).trans ((Complex.abs_re_le_norm (1 - f s)).trans hs)
    rw [Complex.sub_re, Complex.one_re] at h
    linarith
  change z * m + (∫ s, f s ∂κ) = 0 at zero
  have re := congrArg Complex.re zero
  have eq : (∫ s, (f s).re ∂κ) = (∫ s, f s ∂κ).re := integral_re int
  rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.zero_re, ← eq] at re
  have tiny : (∫ s, (f s).re ∂κ) = 0 := by
    linarith only [re, mul_nonneg hr hm, integral_nonneg_of_ae nn]
  have fi : Integrable f κ := int
  have ae := (integral_eq_zero_iff_of_nonneg_ae nn fi.re).mp tiny
  change f =ᵐ[κ] (fun _ => 0)
  filter_upwards [ae, bound] with s hs b
  change (f s).re = 0 at hs
  have sq := pow_le_pow_left₀ (norm_nonneg _) b 2
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, hs] at sq
  exact Complex.ext hs (show (f s).im = 0 by nlinarith)

/-- Nonvanishing of the curvature representation of the endpoint
transform, including imaginary arguments. The measure can be infinite. -/
theorem cap_nonvanishing {κ : Measure ℝ} {z : ℂ} {m : ℝ}
    (hm : 0 < m) (hz : z ≠ 0) (hr : 0 ≤ z.re)
    (support : ∀ᵐ s ∂κ, 0 ≤ s)
    (int : Integrable (fun s : ℝ => 1 - Complex.exp (-(s : ℂ) * z)) κ) :
    z * m + (∫ s : ℝ, 1 - Complex.exp (-(s : ℂ) * z) ∂κ) ≠ 0 := by
  intro zero
  have vanish := cap_zero_ae hm.le hr support int zero
  rw [integral_congr_ae vanish, integral_zero, add_zero] at zero
  exact mul_ne_zero hz (Complex.ofReal_ne_zero.mpr hm.ne') zero

/-- For a zero intercept, one strict bend below unit depth excludes a
zero on the closed right half of the punctured unit disk. The curvature
measure may have infinite mass or atoms, including an atom at zero. -/
theorem cap_nonvanishing_of_bend {κ : Measure ℝ} {z : ℂ} {u : ℝ}
    (hu : 0 < u) (small : u ≤ 1) (hz : z ≠ 0) (hr : 0 ≤ z.re) (unit : ‖z‖ ≤ 1)
    (support : ∀ᵐ s ∂κ, 0 ≤ s)
    (bend : u * (∫ s : ℝ, min 1 s ∂κ) < ∫ s : ℝ, min u s ∂κ) :
    (∫ s : ℝ, 1 - Complex.exp (-(s : ℂ) * z) ∂κ) ≠ 0 := by
  have pos : 0 < ∫ s : ℝ, min u s ∂κ := by
    refine lt_of_le_of_lt (mul_nonneg hu.le (integral_nonneg_of_ae ?_)) bend
    filter_upwards [support] with s hs
    exact le_min zero_le_one hs
  have finite : Integrable (fun s : ℝ => min u s) κ := by
    by_contra no
    exact pos.ne' (integral_undef no)
  have int : Integrable (fun s : ℝ => 1 - Complex.exp (-(s : ℂ) * z)) κ := by
    have cont : Continuous (fun s : ℝ => 1 - Complex.exp (-(s : ℂ) * z)) := by fun_prop
    refine (finite.const_mul (2/u)).mono' cont.aestronglyMeasurable ?_
    filter_upwards [support] with s hs
    change ‖1 - Complex.exp (-(s : ℂ) * z)‖ ≤ 2/u * min u s
    rcases le_total u s with le | le
    · rw [min_eq_left le,div_mul_cancel₀ _ hu.ne']
      have e : ‖Complex.exp (-(s : ℂ) * z)‖ ≤ 1 := by
        rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re, Complex.neg_re,
          Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hr
      exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    · rw [min_eq_right le,norm_sub_rev]
      have norm : ‖-(s : ℂ) * z‖ ≤ s := by
        rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
        exact mul_le_of_le_one_right hs unit
      refine (Complex.norm_exp_sub_one_le (norm.trans (le.trans small))).trans ?_
      exact mul_le_mul ((le_div_iff₀ hu).mpr (by linarith)) norm (norm_nonneg _) (by positivity)
  intro zero
  have ae := cap_zero_ae (m := 0) le_rfl hr support int (by simpa using zero)
  have eq : (fun s : ℝ => min u s) =ᵐ[κ] (fun s => u * min 1 s) := by
    filter_upwards [support,ae] with s hs h
    rcases le_or_gt 1 s with big | lt
    · rw [min_eq_left (small.trans big),min_eq_left big,mul_one]
    let w := -(s : ℂ) * z
    have norm : ‖w‖ ≤ 1 := by
      rw [show w = -(s : ℂ) * z by rfl,norm_mul,norm_neg,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg hs]
      exact (mul_le_of_le_one_right hs unit).trans lt.le
    have bounds := abs_le.mp ((Complex.abs_im_le_norm w).trans norm)
    have exp : Complex.exp w = Complex.exp 0 := by
      rw [Complex.exp_zero]
      exact (sub_eq_zero.mp h).symm
    have e := Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (by linarith [Real.two_le_pi] : -Real.pi < w.im)
      (by linarith [Real.two_le_pi]) (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]) exp
    have sz := (mul_eq_zero.mp (show -(s : ℂ) * z = 0 from e)).resolve_right hz
    have sz' : s = 0 := by simpa using sz
    rw [sz',min_eq_right hu.le,min_eq_right zero_le_one,mul_zero]
  have same := integral_congr_ae eq
  rw [integral_const_mul] at same
  exact bend.ne same.symm

/-- A single lower test and a unit-depth upper bound give the strict
bend required in the zero-intercept case of the reduced test. -/
theorem reduced_cap {κ : Measure ℝ} {z : ℂ} {V c C : ℝ}
    (hv : 2 ≤ V) (gap : C < V*c) (hz : z ≠ 0) (hr : 0 ≤ z.re) (unit : ‖z‖ ≤ 1)
    (support : ∀ᵐ s ∂κ, 0 ≤ s)
    (top : (∫ s : ℝ, min 1 s ∂κ) ≤ C)
    (bottom : c/V^8 ≤ ∫ s : ℝ, min (1/V^9) s ∂κ) :
    (∫ s : ℝ, 1 - Complex.exp (-(s : ℂ) * z) ∂κ) ≠ 0 := by
  have one : 1 ≤ V := by linarith
  have p := zero_lt_one.trans_le one
  refine cap_nonvanishing_of_bend (u := 1/V^9) (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact one_le_pow₀ one))
    hz hr unit support ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left top (by positivity)) (lt_of_lt_of_le ?_ bottom)
  rw [one_div,inv_mul_eq_div,div_lt_div_iff₀ (by positivity) (by positivity)]
  calc
    _ < (V*c)*V^8 := mul_lt_mul_of_pos_right gap (by positivity)
    _ = _ := by ring

/-- For a measure on pairs, take d to be their angular distance on
a short arc. An integrable logarithm makes the dyadic costs summable.
No estimate on the mass of each individual ball is assumed. -/
theorem energy_blocks {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d : Ω → ℝ} (dm : Measurable d)
    (hd : ∀ᵐ x ∂μ, 0 < d x ∧ d x ≤ 1) (hi : Integrable (fun x => Real.log (d x)) μ) :
    Summable fun i : ℕ =>
      (2 : ℝ) ^ i * μ.real {x | d x ≤ Real.exp (-((2 : ℝ) ^ i) / 16)} := by
  let S (i : ℕ) := {x | d x ≤ Real.exp (-((2 : ℝ) ^ i) / 16)}
  have ms (i : ℕ) : MeasurableSet (S i) := measurableSet_le dm measurable_const
  let f (i : ℕ) := (S i).indicator (fun _ => (2 : ℝ) ^ i)
  have int (i : ℕ) : Integrable (f i) μ := (integrable_const _).indicator (ms i)
  change Summable (fun i : ℕ => (2 : ℝ) ^ i * μ.real (S i))
  refine summable_of_sum_range_le (c := ∫ x, (-32 : ℝ) * Real.log (d x) ∂μ)
    (fun i => mul_nonneg (pow_nonneg (by norm_num) _) measureReal_nonneg) ?_
  intro n
  have cost (i : ℕ) : (2 : ℝ) ^ i * μ.real (S i) = ∫ x, f i x ∂μ := by
    unfold f
    rw [integral_indicator_const _ (ms i), smul_eq_mul, mul_comm]
  simp_rw [cost]
  rw [← integral_finsetSum _ (fun i _ => int i)]
  refine integral_mono_ae (integrable_finsetSum _ (fun i _ => int i)) (hi.const_mul _) ?_
  filter_upwards [hd] with x hx
  have bound (k : ℕ) : (∑ i ∈ Finset.range k, f i x) ≤ (2 : ℝ) ^ k ∧
      (∑ i ∈ Finset.range k, f i x) ≤ -32 * Real.log (d x) := by
    induction k with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, pow_zero]
      exact ⟨zero_le_one, mul_nonneg_of_nonpos_of_nonpos (by norm_num)
        (Real.log_nonpos hx.1.le hx.2)⟩
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      by_cases h : x ∈ S k
      · have log := (Real.log_le_iff_le_exp hx.1).2
          (show d x ≤ Real.exp (-((2 : ℝ) ^ k) / 16) from h)
        rw [show f k x = 2 ^ k from indicator_of_mem h (fun _ => (2 : ℝ) ^ k)]
        constructor <;> linarith only [ih.1, log]
      · rw [show f k x = 0 from indicator_of_notMem h (fun _ => (2 : ℝ) ^ k), add_zero]
        exact ⟨by linarith only [ih.1, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k], ih.2⟩
  exact (bound n).2

/-- A relative bound for the increments of the discrete slopes keeps
all slopes in a block comparable. The error is measured at the later
endpoint, as in the averaged Jensen estimate. -/
theorem slope_block {m : ℕ → ℝ} {a : ℝ} {k : ℕ}
    (mono : Monotone m)
    (step : ∀ i < k, m (i + 1) - m i ≤ a * m (i + 1))
    (ha : 0 ≤ a) (small : (k : ℝ) * a ≤ 1 / 2) :
    m k ≤ (1 + 2 * k * a) * m 0 := by
  have bound (j : ℕ) (hj : j ≤ k) : m j - m 0 ≤ j * a * m k := by
    induction j with
    | zero => simp
    | succ j ih =>
      have next := (step j hj).trans (mul_le_mul_of_nonneg_left (mono hj) ha)
      have prev := ih (Nat.le_of_succ_le hj)
      rw [Nat.cast_succ]
      linarith only [next, prev]
  have gap := bound k le_rfl
  have pos := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr (mono (Nat.zero_le k)))
  linarith only [gap, pos]

/-- Summable relative losses at dyadic log radii give a uniform bound
on a nondecreasing nonnegative mean zero count. -/
theorem dyadic_count {N : ℝ → ℝ} {T : ℝ} {err : ℕ → ℝ}
    (ht : 0 < T) (mono : Monotone N) (hn : ∀ x, 0 ≤ N x)
    (he : ∀ i, 0 ≤ err i) (hs : Summable err)
    (step : ∀ i : ℕ, N (2 ^ (i + 1) * T) ≤ (1 + err i) * N (2 ^ i * T))
    (x : ℝ) : N x ≤ Real.exp (∑' i, err i) * N T := by
  have bd (k : ℕ) : N (2 ^ k * T) ≤ Real.exp (∑ i ∈ Finset.range k, err i) * N T := by
    induction k with
    | zero => simp
    | succ i ih =>
      refine (step i).trans ?_
      have h : 1 + err i ≤ Real.exp (err i) := by
        rw [add_comm]
        exact Real.add_one_le_exp _
      rw [Finset.sum_range_succ, Real.exp_add, mul_comm _ (Real.exp (err i)), mul_assoc]
      exact mul_le_mul h ih (hn _) (Real.exp_pos _).le
  have lim : Tendsto (fun k : ℕ => (2 : ℝ) ^ k * T) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 from one_lt_two)).atTop_mul_const ht
  obtain ⟨k, hk⟩ := (lim.eventually (eventually_ge_atTop x)).exists
  exact ((mono hk).trans (bd k)).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (hs.sum_le_tsum _ (fun i _ => he i))) (hn T))

/-- Upward crossings cover a range of indices even for a nonmonotone
sequence of counts. The finite family of groups may overcount crossings. -/
theorem crossing_budget {ι : Type*} (groups : Finset ι) (indices : ι → Finset ℕ)
    {M : ℕ → ℕ} {a b N : ℕ} (hab : a ≤ b) (low : M a < N) (high : 2 * N ≤ M b)
    (cover : ∀ n, a ≤ n → n < b → ∀ k ∈ Finset.Ico N (2 * N),
      M n < k → k ≤ M (n + 1) → ∃ i ∈ groups, k ∈ indices i) :
    N ≤ ∑ i ∈ groups, (indices i).card := by
  have sub : Finset.Ico N (2 * N) ⊆ groups.biUnion indices := by
    intro k hk
    have H := Finset.mem_Ico.mp hk
    have ex : ∃ t, a ≤ t ∧ k ≤ M t := ⟨b, hab, by omega⟩
    let t := Nat.find ex
    have ht : a ≤ t ∧ k ≤ M t := Nat.find_spec ex
    have tb : t ≤ b := Nat.find_min' ex ⟨hab, by omega⟩
    have at' : a < t := by
      by_contra! h
      rw [show t = a by omega] at ht
      omega
    have prev : M (t - 1) < k := by
      by_contra! h
      exact Nat.find_min ex (show t - 1 < t by omega) ⟨by omega, h⟩
    apply Finset.mem_biUnion.mpr
    apply cover (t - 1) (by omega) (by omega) k hk prev
    rw [show t - 1 + 1 = t by omega]
    exact ht.2
  have h := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  rw [Nat.card_Ico, show 2 * N - N = N by omega] at h
  exact h

/-- In a long enough interval of indices (l,u], an aligned block falls
entirely on one side of the comparison count q. The grid starts after a. -/
theorem aligned_block (a l u m q : ℕ) (ha : a ≤ l) (hm : 0 < m)
    (size : l + 4 * m ≤ u ∨ (m = 1 ∧ l < u)) :
    ∃ k : ℕ, l ≤ a + k * m ∧ a + k * m + m ≤ u ∧
      (a + k * m + m ≤ q ∨ q ≤ a + k * m) := by
  have fit (b : ℕ) (ab : a ≤ b) : ∃ k : ℕ, b ≤ a + k * m ∧ a + k * m < b + m := by
    let r := b - a + m - 1
    have eq := Nat.mod_add_div r m
    have lt := Nat.mod_lt r hm
    refine ⟨r / m, ?_⟩
    rw [Nat.mul_comm (r / m) m]
    dsimp [r] at *
    omega
  obtain ⟨k, kl, ku⟩ := fit l ha
  by_cases ok : a + k * m + m ≤ q ∨ q ≤ a + k * m
  · exact ⟨k, kl, by omega, ok⟩
  obtain ⟨j, jl, ju⟩ := fit q (by omega)
  exact ⟨j, by omega, by omega, Or.inr jl⟩

/-- An index gap on a block telescopes to a difference of just two
potentials at each of the two comparison points. -/
theorem potential_gap (P Q : ℕ → ℝ) (i m : ℕ) (gap : ℝ)
    (sep : ∀ k, i ≤ k → k < i + m →
      gap ≤ (P k - P (k + 1)) - (Q k - Q (k + 1))) :
    m * gap ≤ (P i - P (i + m)) - (Q i - Q (i + m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have last := sep (i + m) (by omega) (by omega)
    have first := ih fun k hk lt => sep k hk (by omega)
    rw [Nat.cast_succ, Nat.add_succ]
    linarith only [last, first]

end Matheron.Contact
