import RateCompact

open Filter Set Metric
open scoped Topology NNReal
noncomputable section
namespace Matheron.Scales
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : C(E,ℝ)} {R : ℝ≥0}

/-- Equal spacing in the logarithm of the scale. Both the mesh and the
fraction of terms lost in a shift by a fixed distance tend to zero. -/
def grid (n : ℕ) : Scales where
  len := (n+1)^2
  nonzero := by positivity
  t j := Real.exp ((n+1 : ℝ) + (j : ℝ)/(n+1))
  pos _ := Real.exp_pos _

private theorem mesh : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem grid_escapes : Escapes grid := by
  intro r
  filter_upwards [(Real.tendsto_exp_atTop.comp mesh).eventually (eventually_ge_atTop r)]
    with n hn
  intro i _
  exact hn.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))

private theorem boundary_sum (f : ℕ → ℝ) (N k : ℕ) {C : ℝ} (h : ∀ i, ‖f i‖ ≤ C) :
    ‖(∑ i ∈ Finset.range N, f (k+i)) - ∑ i ∈ Finset.range N, f i‖ ≤ k * (2*C) := by
  have b (j : ℕ) : ‖∑ i ∈ Finset.range k, f (j+i)‖ ≤ k * C := by
    simpa using norm_sum_le_of_le (Finset.range k) (fun i _ => h (j+i))
  have eq := Finset.sum_range_add f k N
  rw [add_comm k N,Finset.sum_range_add] at eq
  have id : (∑ i ∈ Finset.range N, f (k+i)) - ∑ i ∈ Finset.range N, f i =
      (∑ i ∈ Finset.range k, f (N+i)) - ∑ i ∈ Finset.range k, f i := by linarith
  rw [id]
  have z := b 0
  simp only [zero_add] at z
  exact (norm_sub_le _ _).trans ((add_le_add (b N) z).trans_eq (by ring))

private theorem shift (lip : LipschitzWith R F) (x : E) (n k : ℕ) :
    let q := Real.exp ((k : ℝ)/(n+1))
    ‖(grid n).rate F (q • x) - q * (grid n).rate F x‖ ≤
      q * ((k : ℝ)/(n+1)/(n+1)) * (2 * (R * ‖x‖)) := by
  intro q
  let f (i : ℕ) := (F ((grid n).t i • x) - F 0) / (grid n).t i
  have eq (i : ℕ) : (grid n).t (k+i) = (grid n).t i * q := by
    unfold q grid
    simp only [Nat.cast_add,← Real.exp_add]
    congr 1
    ring
  have step (i : ℕ) :
      (F ((grid n).t i • q • x) - F 0) / (grid n).t i = q * f (k+i) := by
    unfold f
    rw [eq,smul_smul]
    have hq : 0 < q := Real.exp_pos _
    have ht := (grid n).pos i
    field_simp
  have d : (grid n).rate F (q • x) - q * (grid n).rate F x =
      (q * ((grid n).len : ℝ)⁻¹) * ((∑ i ∈ Finset.range (grid n).len, f (k+i)) -
        ∑ i ∈ Finset.range (grid n).len, f i) := by
    simp only [rate_apply,avg,smul_eq_mul,step,← Finset.mul_sum]
    change _ - q * (_ * ∑ i ∈ Finset.range (grid n).len, f i) = _
    ring
  have qp : 0 < q := Real.exp_pos _
  rw [d,norm_mul,Real.norm_of_nonneg (by positivity)]
  have b := boundary_sum f (grid n).len k (fun i => norm_step lip x ((grid n).pos i))
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_
  simp only [grid,Nat.cast_pow,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,← inv_pow]
  ring

private theorem commute (lip : LipschitzWith R F) (x : E) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun n => (grid n).rate F (r • x) - r * (grid n).rate F x) atTop (𝓝 0) := by
  let k (n : ℕ) := ⌊Real.log r * ((n:ℝ)+1)⌋₊
  let q (n : ℕ) := Real.exp ((k n : ℝ)/(n+1))
  have hk : Tendsto (fun n => (k n : ℝ)/(n+1)) atTop (𝓝 (Real.log r)) :=
    (tendsto_nat_floor_mul_div_atTop (Real.log_nonneg hr)).comp mesh
  have hq : Tendsto q atTop (𝓝 r) := by
    simpa only [Real.exp_log (lt_of_lt_of_le zero_lt_one hr)] using hk.rexp
  have h0 : Tendsto (fun n => (grid n).rate F (q n • x) - q n * (grid n).rate F x)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto
      (fun n => q n * ((k n : ℝ)/(n+1)/(n+1)) * (2*(R * ‖x‖))) atTop (𝓝 0) by
        simpa using (hq.mul (hk.div_atTop mesh)).mul_const (2*((R : ℝ) * ‖x‖)))
    exact Eventually.of_forall fun n => shift lip x n (k n)
  have he : Tendsto (fun n => (grid n).rate F (r • x) - (grid n).rate F (q n • x))
      atTop (𝓝 0) := by
    have d := (hq.smul_const x).dist (tendsto_const_nhds (x := r • x))
    rw [dist_self] at d
    apply squeeze_zero_norm' _ (by simpa only [mul_zero] using d.const_mul (R : ℝ))
    filter_upwards with n
    rw [← dist_eq_norm,dist_comm]
    exact ((grid n).rate_lipschitz lip).dist_le_mul _ _
  have hx : Tendsto (fun n => (q n-r) * (grid n).rate F x) atTop (𝓝 0) := by
    have e := (hq.sub_const r).norm.mul_const ((R : ℝ)*‖x‖)
    simp only [sub_self,norm_zero,zero_mul] at e
    apply squeeze_zero_norm' _ e
    filter_upwards with n
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa using ((grid n).rate_lipschitz lip).dist_le_mul x 0
  have d := (he.add h0).add hx
  rw [zero_add,zero_add] at d
  apply d.congr'
  filter_upwards with n
  ring

/-- All pointwise limits along the grid are positively homogeneous. -/
theorem homogeneous (lip : LipschitzWith R F) {k : ℕ → ℕ} (hk : StrictMono k)
    {a : C(E,ℝ)} (ha : ∀ x, Tendsto (fun n => (grid (k n)).rate F x) atTop (𝓝 (a x))) :
    ∀ r : ℝ, 0 < r → ∀ x, a (r • x) = r * a x := by
  have large (r : ℝ) (hr : 1 ≤ r) (x : E) : a (r • x) = r * a x :=
    sub_eq_zero.mp (tendsto_nhds_unique ((ha (r • x)).sub ((ha x).const_mul r))
      ((commute lip x hr).comp hk.tendsto_atTop))
  intro r hr x
  rcases le_total 1 r with h|h
  · exact large r h x
  · have t := large r⁻¹ (one_le_inv₀ hr |>.mpr h) (r • x)
    rw [inv_smul_smul₀ hr.ne'] at t
    rw [t,mul_inv_cancel_left₀ hr.ne']

end Matheron.Scales
