import SlopePolynomial
import QuotientCircle

/-! Division on a fixed circle for the actual tilted transform. A zero of
the leading jet forces the normalized transform to tend to zero. The
complementary factor need not be bounded separately before rescaling. -/
open MeasureTheory Set Metric Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Liu

/-- Fix one circle and a positive lower bound for all nearby parameters. -/
theorem uniform_circle {A : ℝ × ℂ → ℂ}
    (ca : Continuous A) (an : AnalyticOnNhd ℂ (fun z => A (0,z)) univ)
    (nz : ∃ z, A (0,z) ≠ 0) (w : ℂ) :
    ∃ r > 0, ∃ c > 0, ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ sphere w r, c < ‖A (t,z)‖ := by
  obtain ⟨y,hy⟩ := nz
  have off := (an w (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero.resolve_left (by
    intro h
    exact hy (an.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0:ℂ)))
      isPreconnected_univ (mem_univ w) h (mem_univ y)))
  obtain ⟨s,hs,sub⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp off)
  let r := s/2
  have pr : 0 < r := by unfold r; positivity
  have rim (z : ℂ) (hz : z ∈ sphere w r) : A (0,z) ≠ 0 := by
    have e := mem_sphere.mp hz
    exact sub (show z ∈ ball w s by rw [mem_ball,e]; unfold r; linarith)
      (show z ≠ w from dist_pos.mp (e.symm ▸ pr))
  have hsph := isCompact_sphere w r
  obtain ⟨x,hx,lo⟩ := hsph.exists_isMinOn (NormedSpace.sphere_nonempty.mpr pr.le)
    (show Continuous (fun z => ‖A (0,z)‖) from (ca.comp (continuous_const.prodMk continuous_id)).norm).continuousOn
  let c := ‖A (0,x)‖ / 2
  have pc : 0 < c := half_pos (norm_pos_iff.mpr (rim x hx))
  have uniform := tube_eventually (x := (0:ℝ)) hsph (p := fun p => c < ‖A p‖) (by
    intro z hz
    exact (ca.norm.tendsto (0,z)).eventually (lt_mem_nhds
      ((half_lt_self (norm_pos_iff.mpr (rim x hx))).trans_le (lo hz))))
  exact ⟨r,pr,c,pc,uniform⟩

/-- A continuous family with a nontrivial entire limit. At a zero of
the limit, every locally bounded product with entire cofactors decays. -/
theorem decay_at_zero (A : ℝ × ℂ → ℂ) (B : ℝ → ℂ → ℂ)
    (ca : Continuous A) (an : AnalyticOnNhd ℂ (fun z => A (0,z)) univ)
    (nz : ∃ z, A (0,z) ≠ 0) (db : ∀ t, Differentiable ℂ (B t))
    (major : ∀ w : ℂ, ∀ r : ℝ, 0 < r → ∃ M : ℝ, ∀ᶠ t : ℝ in atTop,
      ∀ z ∈ sphere w r, ‖A (t⁻¹,z) * B t z‖ ≤ M)
    (w : ℂ) (zero : A (0,w) = 0) :
    Tendsto (fun t : ℝ => A (t⁻¹,w) * B t w) atTop (𝓝 0) := by
  obtain ⟨r,pr,c,pc,uniform⟩ := uniform_circle ca an nz w
  obtain ⟨M,bd⟩ := major w r pr
  have small : Tendsto (fun t : ℝ => ‖A (t⁻¹,w)‖ * (M/c)) atTop (𝓝 0) := by
    have h := ((ca.norm.tendsto (0,w)).comp
      (tendsto_inv_atTop_zero.prodMk_nhds (tendsto_const_nhds (x := w)))).mul_const (M/c)
    simpa only [Function.comp_def,zero,norm_zero,zero_mul] using h
  refine squeeze_zero_norm' ?_ small
  filter_upwards [bd,tendsto_inv_atTop_zero.eventually uniform] with t bound pos
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left (Complex.norm_le_of_forall_mem_frontier_norm_le
    isBounded_closedBall (db t).diffContOnCl ?_ (subset_closure (mem_closedBall_self pr.le)))
    (norm_nonneg _)
  intro z hz
  rw [frontier_closedBall _ pr.ne'] at hz
  have b := bound z hz
  rw [norm_mul] at b
  rw [le_div_iff₀ pc,mul_comm]
  exact (mul_le_mul_of_nonneg_right (pos z hz).le (norm_nonneg _)).trans b

local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {K : Set E} {f : V → ℂ}

/-- Tilting by a real direction gives a probability transform. -/
def shiftedTilt (K : Set E) (m : V) (t : ℝ) (v : V) :=
  exponentialTransform K (v + (t:ℂ) • m) / exponentialTransform K ((t:ℂ) • m)

def tiltTrace (K : Set E) (m u : V) (t : ℝ) (z : ℂ) :=
  exponentialTransform K (z • u + (t:ℂ) • m) / exponentialTransform K ((t:ℂ) • m)

theorem real_normalizer {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) :
    exponentialTransform K (axis v) = (laplace K v : ℂ) := by
  unfold exponentialTransform laplace
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (Eventually.of_forall fun x => (Complex.ofReal_exp ⟪v,x⟫).symm)

theorem shiftedTilt_le (hK : Body K) (m : E) (t : ℝ) (v : V)
    {R : ℝ} (b : ∀ x ∈ K, ‖Complex.exp (v x)‖ ≤ R) :
    ‖shiftedTilt K (axis m) t v‖ ≤ R := by
  rw [shiftedTilt,axis_scale,real_normalizer,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (hK.laplace_pos _).le,div_le_iff₀ (hK.laplace_pos _)]
  have it : IntegrableOn (fun x => Real.exp ⟪t • m,x⟫) K volume :=
    (Real.continuous_exp.comp (innerSL ℝ (t • m)).continuous).continuousOn.integrableOn_compact
      hK.compact
  rw [laplace,← integral_const_mul]
  refine norm_integral_le_of_norm_le (it.const_mul R) ?_
  filter_upwards [ae_restrict_mem hK.compact.measurableSet] with x hx
  change ‖Complex.exp (v x + (⟪t • m,x⟫:ℂ))‖ ≤ _
  rw [Complex.exp_add,norm_mul,Complex.norm_exp (⟪t • m,x⟫:ℂ),Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (b x hx) (Real.exp_pos _).le

theorem shiftedTilt_bound (hK : Body K) (m : E) {v : ℂ → V} (cv : Continuous v)
    (w : ℂ) (r : ℝ) :
    ∃ M : ℝ, ∀ t : ℝ, ∀ z ∈ sphere w r, ‖shiftedTilt K (axis m) t (v z)‖ ≤ M := by
  obtain ⟨R,b⟩ := ((isCompact_sphere w r).prod hK.compact).exists_bound_of_continuousOn
    (f := fun p : ℂ × E => Complex.exp (v p.1 p.2)) (by fun_prop)
  exact ⟨R,fun t z hz => shiftedTilt_le hK m t (v z) (fun x hx => b (z,x) ⟨hz,hx⟩)⟩

theorem tiltTrace_bound (hK : Body K) (m : E) (u : V) (w : ℂ) (r : ℝ) :
    ∃ M : ℝ, ∀ t : ℝ, ∀ z ∈ sphere w r, ‖tiltTrace K (axis m) u t z‖ ≤ M := by
  exact shiftedTilt_bound hK m (v := fun z : ℂ => z • u) (by fun_prop) w r

def TransformDivisor (K : Set E) (f : V → ℂ) : Prop :=
  ∃ g : V → ℂ, AnalyticOnNhd ℂ g univ ∧ ∀ v, exponentialTransform K v = f v * g v

theorem TransformDivisor.recenter (h : TransformDivisor K f) (p : E) :
    TransformDivisor K (recentered f p) := by
  obtain ⟨g,an,e⟩ := h
  refine ⟨fun v => g v * Complex.exp (v p),fun v _ => (an v (mem_univ _)).mul
    ((evalDual p).analyticAt v).cexp',fun v => ?_⟩
  rw [e,recentered,Complex.exp_neg]
  field_simp

def Along (f : V → ℂ) (m : V) (d : ℕ) : Prop :=
  ∀ (v : V) (t : ℂ), f (v + t • m) = ∑ k ∈ Finset.range (d+1),
    (k.factorial : ℂ)⁻¹ * lineJet f k m v * t^k

def revSum (a : ℕ → ℂ) (d : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (d+1), a k * (x:ℂ)^(d-k)

theorem revSum_zero (a : ℕ → ℂ) (d : ℕ) : revSum a d 0 = a d := by
  unfold revSum
  rw [Finset.sum_range_succ,Finset.sum_eq_zero]
  · simp
  · intro k hk
    have lt := Finset.mem_range.mp hk
    rw [Complex.ofReal_zero,zero_pow (by omega : d-k ≠ 0),mul_zero]

theorem revSum_recover (b : ℕ → ℂ) (d : ℕ) {t : ℝ} (ht : t ≠ 0) :
    revSum b d t⁻¹ * (t:ℂ)^d = ∑ k ∈ Finset.range (d+1), b k * (t:ℂ)^k := by
  rw [revSum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [Complex.ofReal_inv,inv_pow,mul_assoc]
  have a : ((t:ℂ)^(d-k))⁻¹ * (t:ℂ)^d = (t:ℂ)^k := by
    rw [← div_eq_inv_mul,div_eq_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht)),
      ← pow_add,Nat.add_sub_of_le le]
  rw [a]

/-- Reverse the polynomial on the horizontal line. Its value at zero is
the top coefficient, even if the chosen direction has smaller degree. -/
def reversedJet (f : V → ℂ) (m : V) (d : ℕ) (x : ℝ) (v : V) : ℂ :=
  revSum (fun k => (k.factorial : ℂ)⁻¹ * lineJet f k m v) d x

theorem reversedJet_continuous (an : AnalyticOnNhd ℂ f univ) (m : V) (d : ℕ) :
    Continuous (fun p : ℝ × V => reversedJet f m d p.1 p.2) := by
  have c (k : ℕ) : Continuous (lineJet f k m) := (analytic_lineJet an k _).continuous
  unfold reversedJet revSum
  fun_prop

theorem reversedJet_zero (f : V → ℂ) (m : V) (d : ℕ) (v : V) :
    reversedJet f m d 0 v = (d.factorial : ℂ)⁻¹ * lineJet f d m v := by
  exact revSum_zero _ _

theorem Along.recover {m : V} {d : ℕ} (e : Along f m d) (v : V) {t : ℝ} (ht : t ≠ 0) :
    reversedJet f m d t⁻¹ v * (t:ℂ)^d = f (v + (t:ℂ) • m) := by
  rw [e,reversedJet,revSum_recover _ _ ht]

/-- Unlike a formal expansion with padding, the top coefficient must
be nonzero somewhere on the line under consideration. -/
theorem Along.trace_zero (hK : Body K) (div : TransformDivisor K f)
    (an : AnalyticOnNhd ℂ f univ) {m u : V} (real : ∃ y, m = axis y)
    {d : ℕ} (e : Along f m d) (nz : ∃ z : ℂ, lineJet f d m (z • u) ≠ 0)
    (w : ℂ) (zero : lineJet f d m (w • u) = 0) :
    Tendsto (fun t => tiltTrace K m u t w) atTop (𝓝 0) := by
  obtain ⟨y,rfl⟩ := real
  obtain ⟨g,ag,fact⟩ := div
  let A (p : ℝ × ℂ) := reversedJet f (axis y) d p.1 (p.2 • u)
  let B (t : ℝ) (z : ℂ) := (t:ℂ)^d * g (z • u + (t:ℂ) • axis y) /
    exponentialTransform K ((t:ℂ) • axis y)
  have ca : Continuous A := by
    have c (k : ℕ) : Continuous (lineJet f k (axis y)) := (analytic_lineJet an k _).continuous
    unfold A reversedJet revSum
    fun_prop
  have ev (z : ℂ) : A (0,z) = (d.factorial : ℂ)⁻¹ * lineJet f d (axis y) (z • u) :=
    reversedJet_zero f (axis y) d (z • u)
  have aa : AnalyticOnNhd ℂ (fun z => A (0,z)) univ := by
    simp_rw [ev]
    intro z _
    exact analyticAt_const.mul (((analytic_lineJet an d (axis y)) _ (mem_univ _)).comp
      (show AnalyticAt ℂ (fun z : ℂ => z • u) z from analyticAt_id.smul analyticAt_const))
  have db (t : ℝ) : Differentiable ℂ (B t) := by
    have dg : Differentiable ℂ g := fun x => (ag x (mem_univ _)).differentiableAt
    unfold B
    fun_prop
  have id (t : ℝ) (ht : t ≠ 0) (z : ℂ) :
      A (t⁻¹,z) * B t z = tiltTrace K (axis y) u t z := by
    have eq : A (t⁻¹,z) * (t:ℂ)^d = f (z • u + (t:ℂ) • axis y) :=
      e.recover (z • u) ht
    rw [tiltTrace,fact,← eq]
    unfold B
    rw [← mul_div_assoc,← mul_assoc]
  obtain ⟨z,hz⟩ := nz
  have nontriv : ∃ z, A (0,z) ≠ 0 :=
    ⟨z,by rw [ev]; exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) hz⟩
  have h := decay_at_zero A B ca aa nontriv db (by
    intro v r hr
    obtain ⟨M,bd⟩ := tiltTrace_bound hK y u v r
    refine ⟨M,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht z hz
    rw [id t ht.ne']
    exact bd t z hz) w (by rw [ev,zero,mul_zero])
  exact h.congr' ((eventually_gt_atTop (0:ℝ)).mono fun t ht => id t ht.ne' w)

end Matheron.Liu
