import TurnTube

/-! Put the local turn back into the original Fourier coordinates.
The factors do not have to converge separately. -/
open Set Filter Metric Complex
open scoped Topology ComplexConjugate
noncomputable section
namespace Matheron.DoubleTilt.Turn

variable {F G : ℂ → ℂ → ℂ} {A B : ℕ → ℂ → ℂ → ℂ} {c d r : ℝ}

def SineLimit (A B : ℕ → ℂ → ℂ → ℂ) : Prop :=
  TendstoLocallyUniformly (fun n => Function.uncurry (A n * B n))
    (fun p => sinc p.1 * sin p.2) atTop

def ConjugateZeros (F G : ℂ → ℂ → ℂ) : Prop :=
  ∀ w z, F w z * G w z = 0 → F (conj w) (conj z) * G (conj w) (conj z) = 0

def Separate (F G : ℂ → ℂ → ℂ) (c d R : ℝ) : Prop :=
  ∀ w z : ℝ, |w-c| ≤ R → |z-d| ≤ R → F w z = 0 → G w z ≠ 0

def ClearBox (F : ℂ → ℂ → ℂ) (c d r : ℝ) : Prop :=
  ∀ w ∈ closedBall (c:ℂ) r, Clear F w d r

private def tilted (c d : ℝ) (a : ℂ) (F : ℂ → ℂ → ℂ) (v u : ℂ) :=
  a * F (c+(u+v)) (d+(u-v))

private theorem analytic_tilt (c d : ℝ) (a : ℂ) (df : Differentiable ℂ (Function.uncurry F)) :
    Continuous (Function.uncurry (tilted c d a F)) ∧ ∀ v, Differentiable ℂ (tilted c d a F v) := by
  refine ⟨continuous_const.mul (df.continuous.comp (show Continuous
    (fun p : ℂ × ℂ => ((c:ℂ)+(p.2+p.1),(d:ℂ)+(p.2-p.1))) by fun_prop)),?_⟩
  intro v
  exact differentiable_const _ |>.mul (df.comp (show Differentiable ℂ
    (fun u : ℂ => ((c:ℂ)+(u+v),(d:ℂ)+(u-v))) by fun_prop))

private theorem clear_box {a : ℂ} (hr : 0 < r) (clear : Misses (tilted c d a F) r) :
    ClearBox F c d r := by
  intro w hw z hz hit
  rw [mem_closedBall,dist_eq_norm] at hw hz
  let v := ((w-c)-(z-d))/2
  let u := ((w-c)+(z-d))/2
  have hv : v ∈ closedBall (0:ℂ) r := by
    rw [mem_closedBall_zero_iff]
    unfold v
    rw [norm_div,Complex.norm_ofNat]
    linarith [norm_sub_le (w-c) (z-d)]
  have hu : u ∈ closedBall (0:ℂ) (3*r) := by
    rw [mem_closedBall_zero_iff]
    unfold u
    rw [norm_div,Complex.norm_ofNat]
    linarith [norm_add_le (w-c) (z-d)]
  apply clear v hv u hu
  unfold tilted
  rw [show (c:ℂ)+(u+v) = w by unfold u v; ring,
    show (d:ℂ)+(u-v) = z by unfold u v; ring,hit,mul_zero]

private theorem tilt_limit (lim : SineLimit A B) {a : ℂ} (na : a ≠ 0)
    (coef : a = c / (cos c * cos d)) :
    TendstoLocallyUniformly
      (fun n => Function.uncurry (tilted c d a (A n) * tilted c d 1 (B n)))
      (sineModel c d) atTop := by
  let T (p : ℂ × ℂ) := ((c:ℂ)+(p.2+p.1),(d:ℂ)+(p.2-p.1))
  have cv := TendstoLocallyUniformly.comp lim T (by unfold T; fun_prop)
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hk
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε pos
  have p := norm_pos_iff.mpr na
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp cv K hk) (ε/‖a‖) (by positivity)] with n hn
  intro z hz
  have lt := hn z hz
  rw [dist_eq_norm,lt_div_iff₀ p,mul_comm,← norm_mul] at lt
  simpa only [sineModel,← coef,Function.uncurry,Pi.mul_apply,tilted,Function.comp_apply,T,
    one_mul,dist_eq_norm,mul_sub,mul_assoc] using lt

theorem clear_of_sine_limit (lim : SineLimit A B) (nc : (c:ℂ) ≠ 0)
    (hc : sin c = 0) (hd : sin d = 0)
    (da : ∀ n, Differentiable ℂ (Function.uncurry (A n)))
    (db : ∀ n, Differentiable ℂ (Function.uncurry (B n))) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, ConjugateZeros (A n) (B n) →
      Separate (A n) (B n) c d (4*r) → ClearBox (A n) c d r ∨ ClearBox (B n) c d r := by
  let a := (c:ℂ)/(cos c * cos d)
  have na : a ≠ 0 := div_ne_zero nc (mul_ne_zero (cos_ne hc) (cos_ne hd))
  have turns := turns_of_sine_limit nc hc hd
    (fun n => (analytic_tilt c d a (da n)).1) (fun n => (analytic_tilt c d 1 (db n)).1)
    (fun n => (analytic_tilt c d a (da n)).2) (fun n => (analytic_tilt c d 1 (db n)).2)
    (tilt_limit lim na rfl)
  filter_upwards [turns,show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin] with r turn hr
  filter_upwards [turn] with n useTurn
  intro real sep
  refine (useTurn ?_ ?_).imp (clear_box hr) (clear_box hr)
  · intro t _ u _ hit
    unfold tilted at hit ⊢
    rw [one_mul,mul_assoc] at hit
    have eq := real _ _ ((mul_eq_zero.mp hit).resolve_left na)
    simp only [map_add,map_sub,Complex.conj_ofReal] at eq
    rw [one_mul,mul_assoc,eq,mul_zero]
  intro t ht y hy ha hb
  have lf : A n ↑(c+(y+t)) ↑(d+(y-t)) = 0 := by
    push_cast
    exact (mul_eq_zero.mp ha).resolve_left na
  have rg : B n ↑(c+(y+t)) ↑(d+(y-t)) = 0 := by
    push_cast
    simpa only [tilted,one_mul] using hb
  exact sep _ _ (by rw [abs_le]; constructor <;> linarith [ht.1,ht.2,hy.1,hy.2])
    (by rw [abs_le]; constructor <;> linarith [ht.1,ht.2,hy.1,hy.2]) lf rg

end Matheron.DoubleTilt.Turn
