import Kernel
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open MeasureTheory Set Metric Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Matheron.LaplaceTests
variable {a : ℝ}

/-- Complex exponentials in a common weighted uniform norm. -/
def wave (a : ℝ) (z : ℂ) (x y : ℝ) :=
  (Real.exp (-2*a*|x|) : ℂ) * Complex.exp (z*y)

private theorem wave_bound {z : ℂ} (hz : |z.re| < a) {x y : ℝ} (h : |y| ≤ |x|) :
    ‖wave a z x y‖ ≤ Real.exp (-a*|x|) := by
  rw [wave,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_exp,← Real.exp_add, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
  have e := le_abs_self (z.re*y)
  rw [abs_mul] at e
  have k := e.trans (mul_le_mul hz.le h (abs_nonneg _) ((abs_nonneg _).trans hz.le))
  exact Real.exp_le_exp.mpr (by linarith)

def packet (a : ℝ) (z : ℂ) : ℝ →ᵇ ℂ :=
  if h : |z.re| < a then
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => wave a z x x)
      (by unfold wave;fun_prop) 1 fun x =>
        (wave_bound h le_rfl).trans (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ((abs_nonneg _).trans h.le))
            (abs_nonneg _)))
  else 0

theorem packet_apply {z : ℂ} (hz : |z.re| < a) (x : ℝ) : packet a z x = wave a z x x := by
  rw [packet,dite_eq_left hz];rfl

private def clip (n : ℕ) (x : ℝ) := min (n:ℝ) (max (-(n:ℝ)) x)

private def truncation (n : ℕ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (clip n x : ℂ))
    (by unfold clip;fun_prop) n (fun x => by
      rw [Complex.norm_real,Real.norm_eq_abs]
      unfold clip
      exact abs_le.mpr ⟨le_min (by simp) (le_max_left _ _),min_le_left _ _⟩)

private def approx (a : ℝ) (n : ℕ) (z : ℂ) : ℝ →ᵇ ℂ :=
  packet a 0 * NormedSpace.exp (z • truncation n)

private theorem approx_apply (ha : 0 < a) (n : ℕ) (z : ℂ) (x : ℝ) :
    approx a n z x = wave a z x (clip n x) := by
  let ev : (ℝ →ᵇ ℂ) →+* ℂ := {
    toFun := fun f => f x
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }
  have ct : Continuous ev := (BoundedContinuousFunction.evalCLM ℂ x (β := ℂ)).continuous
  change packet a 0 x * ev (NormedSpace.exp (z • truncation n)) = _
  rw [NormedSpace.map_exp ev ct,← Complex.exp_eq_exp_ℂ,
    packet_apply (z := 0) (by simpa using ha)]
  unfold wave
  rw [zero_mul,Complex.exp_zero,mul_one]; rfl

private theorem approximation (ha : 0 < a) :
    TendstoUniformlyOn (approx a) (packet a) atTop {z : ℂ | |z.re| < a} := by
  have t := (Real.tendsto_exp_atBot.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos ha))).const_mul 2
  rw [mul_zero] at t
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [t.eventually (gt_mem_nhds he)] with n hn
  intro z hz
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hn
  apply (BoundedContinuousFunction.norm_le
    (by positivity : 0 ≤ 2 * Real.exp (-a*(n:ℝ)))).mpr
  intro x
  rw [sub_apply,packet_apply hz,approx_apply ha]
  by_cases h : |x| ≤ n
  · have c : clip n x = x := by
      rw [clip,max_eq_right (abs_le.mp h).1,min_eq_right (abs_le.mp h).2]
    rw [c,sub_self,norm_zero];positivity
  have l : |clip n x| ≤ |x| := by
    refine le_trans (b := (n:ℝ)) ?_ (le_of_not_ge h)
    unfold clip
    exact abs_le.mpr ⟨le_min (by simp) (le_max_left _ _),min_le_left _ _⟩
  have b := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (le_of_not_ge h) (neg_nonpos.mpr ha.le))
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((wave_bound hz le_rfl).trans b)
    ((wave_bound hz l).trans b))

theorem analytic_packet (ha : 0 < a) :
    AnalyticOnNhd ℂ (packet a) {z : ℂ | |z.re| < a} := by
  have op : IsOpen {z : ℂ | |z.re| < a} := isOpen_lt Complex.continuous_re.abs continuous_const
  have d (n : ℕ) : Differentiable ℂ (approx a n) := by
    have e : Differentiable ℂ (NormedSpace.exp : (ℝ →ᵇ ℂ) → ℝ →ᵇ ℂ) :=
      fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).differentiableAt
    have g : Differentiable ℂ (fun z : ℂ => z • truncation n) :=
      (differentiable_id (𝕜 := ℂ) (E := ℂ)).smul_const (truncation n)
    exact (e.comp g).const_mul (packet a 0)
  exact ((approximation ha).tendstoLocallyUniformlyOn.differentiableOn
    (.of_forall fun n => (d n).differentiableOn) op).analyticOnNhd op

def modes (a : ℝ) : Submodule ℂ (ℝ →ᵇ ℂ) :=
  Submodule.span ℂ {f | ∃ t : ℝ, |t| < a ∧ f = packet a t}

/-- The quotient by the closed span sees a holomorphic map which
vanishes on a real interval. It therefore vanishes on the imaginary axis. -/
theorem oscillation (ha : 0 < a) (t : ℝ) :
    packet a (t * Complex.I) ∈ (modes a).topologicalClosure := by
  let U := {z : ℂ | |z.re| < a}
  have conn : IsPreconnected U := by
    have eq : U = {z : ℂ | -a < z.re} ∩ {z : ℂ | z.re < a} := by
      ext z; simp [U,abs_lt]
    rw [eq]
    exact ((convex_halfSpace_gt Complex.reLm.isLinear (-a)).inter
      (convex_halfSpace_lt Complex.reLm.isLinear a)).isPreconnected
  let S := (modes a).topologicalClosure
  let : IsClosed (S : Set (ℝ →ᵇ ℂ)) := (modes a).isClosed_topologicalClosure
  have g : AnalyticOnNhd ℂ (S.mkQL ∘ packet a) U :=
    fun z hz => (S.mkQL.analyticAt _).comp (analytic_packet ha z hz)
  have f : Tendsto Complex.ofReal (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  have e : ∃ᶠ z in 𝓝[≠] (0:ℂ), (S.mkQL ∘ packet a) z = 0 := by
    apply f.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds ha)] with x hx h
    exact (Submodule.Quotient.mk_eq_zero S).mpr
      ((modes a).le_topologicalClosure (Submodule.subset_span
        (show packet a x ∈ {f | ∃ t : ℝ, |t| < a ∧ f = packet a t} from
          ⟨x,by rw [abs_of_pos (show 0 < x from hx)];exact h,rfl⟩)))
  have o : (0:ℂ) ∈ U := by simpa [U] using ha
  exact (Submodule.Quotient.mk_eq_zero S).mp
    (g.eqOn_zero_of_preconnected_of_frequently_eq_zero conn o e (show (t:ℂ)*Complex.I ∈ U by
      simpa [U] using ha))

private theorem sine_shift (a t q x : ℝ) :
    wave a (t * Complex.I) x x * (Real.sin (q*x) : ℂ) =
      (wave a ((t-q)*Complex.I) x x - wave a ((t+q)*Complex.I) x x) *
        (Complex.I/2) := by
  simp only [wave,Complex.ofReal_sin,Complex.ofReal_mul,Complex.sin]
  rw [show ((t:ℂ)-q)*Complex.I*x = t*Complex.I*x + -(q*(x:ℂ))*Complex.I by ring,
      show ((t:ℂ)+q)*Complex.I*x = t*Complex.I*x + (q*(x:ℂ))*Complex.I by ring,
      Complex.exp_add,Complex.exp_add]
  ring

/-- Uniformly bounded trigonometric tests, built without a period
quotient. Multiplication by sine translates each of two frequencies. -/
theorem sine_polynomial (ha : 0 < a) (q : ℝ) (p : Polynomial ℝ) (t : ℝ) :
    ∃ f ∈ (modes a).topologicalClosure, ∀ x : ℝ,
      f x = wave a (t*Complex.I) x x * ((p.eval (Real.sin (q*x)) : ℝ) : ℂ) := by
  let S := (modes a).topologicalClosure
  induction p using Polynomial.induction_on' generalizing t with
  | add p q' ih jh =>
    obtain ⟨f,hf,ef⟩ := ih t
    obtain ⟨g,hg,eg⟩ := jh t
    refine ⟨f+g,S.add_mem hf hg,fun x => ?_⟩
    rw [add_apply,ef,eg,Polynomial.eval_add,Complex.ofReal_add,mul_add]
  | monomial n r =>
    simp only [Polynomial.eval_monomial,Complex.ofReal_mul,Complex.ofReal_pow]
    induction n generalizing t with
    | zero =>
      refine ⟨(r:ℂ) • packet a (t*Complex.I),S.smul_mem _ (oscillation ha t),fun x => ?_⟩
      change (r:ℂ) * packet a (t*Complex.I) x = _
      rw [packet_apply (by simpa using ha : |((t:ℂ)*Complex.I).re| < a),pow_zero,mul_one,mul_comm]
    | succ k ih =>
      obtain ⟨f,hf,ef⟩ := ih (t-q)
      obtain ⟨g,hg,eg⟩ := ih (t+q)
      refine ⟨(Complex.I/2) • (f-g),S.smul_mem _ (S.sub_mem hf hg),fun x => ?_⟩
      change Complex.I/2 * (f x - g x) = _
      rw [ef,eg,pow_succ,Complex.ofReal_sub,Complex.ofReal_add,← sub_mul,
        ← mul_assoc, mul_comm (Complex.I/2),← sine_shift]
      ring

def sums (a : ℝ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ {g | ∃ t : ℝ, |t| < a ∧ g = fun x => Real.exp (t*x)}

private theorem real_part {f : ℝ →ᵇ ℂ} (hf : f ∈ modes a) (z : ℂ) :
    ∃ g ∈ sums a, ∀ x : ℝ, (z * f x).re = Real.exp (-2*a*|x|) * g x := by
  unfold modes at hf
  induction hf using Submodule.span_induction generalizing z with
  | mem f h =>
    obtain ⟨t,ht,rfl⟩ := h
    have e : (fun x => Real.exp (t*x)) ∈ sums a := Submodule.subset_span ⟨t,ht,rfl⟩
    refine ⟨z.re • (fun x => Real.exp (t*x)),(sums a).smul_mem _ e,fun x => ?_⟩
    rw [packet_apply (z := t) (by exact ht),wave,← Complex.ofReal_mul,← Complex.ofReal_exp,
      ← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Pi.smul_apply,
      smul_eq_mul]
    ring
  | zero =>
    exact ⟨0,(sums a).zero_mem,by simp⟩
  | add f g _ _ ih jh =>
    obtain ⟨u,hu,eu⟩ := ih z
    obtain ⟨v,hv,ev⟩ := jh z
    refine ⟨u+v,(sums a).add_mem hu hv,fun x => ?_⟩
    rw [add_apply,mul_add,Complex.add_re,eu,ev,Pi.add_apply,mul_add]
  | smul b f _ ih =>
    obtain ⟨u,hu,eu⟩ := ih (z*b)
    refine ⟨u,hu,fun x => ?_⟩
    change (z*(b*f x)).re = _
    rw [← mul_assoc,eu]

private theorem trigonometric {g : ℝ → ℝ} (hg : Continuous g) (bd : ∀ x, |g x| ≤ 1)
    (ha : 0 < a) {ε : ℝ} (he : 0 < ε) :
    ∃ f ∈ (modes a).topologicalClosure, ∀ x : ℝ,
      |Real.exp (-2*a*|x|) * g x - (f x).re| ≤ ε := by
  have t := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (show -2*a < 0 by linarith))).mul_const (2+ε)
  rw [zero_mul] at t
  obtain ⟨R,hr,h⟩ := ((eventually_gt_atTop 0).and (t.eventually (gt_mem_nhds he))).exists
  change Real.exp (-2*a*R) * (2+ε) < ε at h
  let q := (Real.pi/2)/R
  have pq : 0 < q := by unfold q; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1
    (fun y => g (Real.arcsin y/q)) (hg.comp (Real.continuous_arcsin.div_const _)).continuousOn ε he
  obtain ⟨f,hf,ef⟩ := sine_polynomial ha q p 0
  refine ⟨f,hf,fun x => ?_⟩
  have pe := hp (Real.sin (q*x)) (abs_le.mp (Real.abs_sin_le_one _))
  have eq : (f x).re = Real.exp (-2*a*|x|) * p.eval (Real.sin (q*x)) := by
    rw [ef,wave,Complex.ofReal_zero,zero_mul,zero_mul,Complex.exp_zero,mul_one,
      ← Complex.ofReal_mul,Complex.ofReal_re]
  rw [eq,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _),abs_sub_comm]
  by_cases sm : |x| ≤ R
  · have m : |q*x| ≤ Real.pi/2 := by
      rw [abs_mul,abs_of_pos pq]
      exact (mul_le_mul_of_nonneg_left sm pq.le).trans_eq (div_mul_cancel₀ _ hr.ne')
    rw [Real.arcsin_sin' (abs_le.mp m),mul_div_cancel_left₀ _ pq.ne'] at pe
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)))).trans pe.le
  have b := abs_sub_le (p.eval (Real.sin (q*x))) (g (Real.arcsin (Real.sin (q*x))/q)) (g x)
  have l := (abs_sub _ _).trans (add_le_add (bd (Real.arcsin (Real.sin (q*x))/q)) (bd x))
  refine le_trans ?_ h.le
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (le_of_not_ge sm) (by linarith))) (by linarith) (abs_nonneg _) (Real.exp_pos _).le

/-- Bounded continuous real functions are approximated on the whole
line, with a fixed exponential envelope, using only small real slopes. -/
theorem density (ha : 0 < a) {g : ℝ → ℝ} (hg : Continuous g) (bd : ∀ x, |g x| ≤ 1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ h ∈ sums a, ∀ x, |g x - h x| ≤ ε * Real.exp (2*a*|x|) := by
  obtain ⟨f,hf,b⟩ := trigonometric hg bd ha (half_pos he)
  change f ∈ ((modes a).topologicalClosure : Set (ℝ →ᵇ ℂ)) at hf
  rw [Submodule.topologicalClosure_coe] at hf
  obtain ⟨k,hk,h⟩ := Metric.mem_closure_iff.mp hf _ (half_pos he)
  rw [dist_eq_norm] at h
  obtain ⟨p,hp,eq⟩ := real_part hk 1
  refine ⟨p,hp,fun x => ?_⟩
  have l := (Complex.abs_re_le_norm ((f-k) x)).trans
    (((f-k).norm_coe_le_norm x).trans h.le)
  rw [sub_apply,Complex.sub_re] at l
  have q := (abs_sub_le _ _ _).trans (add_le_add (b x) l)
  have e := eq x
  rw [one_mul] at e
  rw [e,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _),add_halves] at q
  rw [show -2*a*|x| = -(2*a*|x|) by ring,Real.exp_neg,inv_mul_eq_div] at q
  exact (div_le_iff₀ (Real.exp_pos _)).mp q

end Matheron.LaplaceTests
