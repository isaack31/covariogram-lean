import MeshEstimate
import ProfileEnergy

/-! First derivative estimate by secants, including corners and finite
endpoints. The reciprocal slope on each cell lies between the same
two constants and decreases as the mesh advances. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Matheron.Contact.Oscillation

variable {ψ φ : ℝ → ℝ} {a b D t k : ℝ}

def sec (ψ : ℝ → ℝ) (x y : ℝ) := (ψ y - ψ x) / (y-x)

def Separated (φ : ℝ → ℝ) (a b t D : ℝ) : Prop :=
  (∀ x y, a ≤ x → x < y → y ≤ b → t + D ≤ sec φ x y) ∨
  (∀ x y, a ≤ x → x < y → y ≤ b → sec φ x y ≤ t - D)

private theorem q_inv (ψ : ℝ → ℝ) (x y : ℝ) : q ψ x y = (sec ψ x y)⁻¹ := by
  rw [q, sec, inv_div]

theorem first_derivative (m : Measurable ψ) (ab : a ≤ b) (p : 0 < D)
    (inc : ∀ x y z, a ≤ x → x < y → y < z → z ≤ b → sec ψ x y ≤ sec ψ y z)
    (gap : Separated ψ a b 0 D) : ‖integral ψ a b‖ ≤ 2 / D := by
  rcases ab.eq_or_lt with rfl|ab
  · simp [integral]
    positivity
  simp only [Separated,zero_add,zero_sub] at gap
  rcases gap with h|h
  · have slope (x y : ℝ) (hx : a ≤ x) (lt : x < y) (hy : y ≤ b) :
        0 < sec ψ x y := p.trans_le (h x y hx lt hy)
    have pos (x y : ℝ) (hx : a ≤ x) (lt : x < y) (hy : y ≤ b) :
        0 < ψ y - ψ x := by
      simpa only [zero_mul] using (lt_div_iff₀ (sub_pos.mpr lt)).mp (slope x y hx lt hy)
    have H : Mesh ψ a b 0 D⁻¹ := by
      refine ⟨m, Or.inl ?_, fun x y l e u => (pos x y l e u).ne', ?_, ?_, ?_⟩
      · intro x hx y hy xy
        rcases xy.eq_or_lt with rfl|lt
        · exact le_rfl
        exact (sub_pos.mp (pos x y hx.1 lt hy.2)).le
      · intro x y l e u
        rw [q_inv]
        exact inv_anti₀ p (h x y l e u)
      · intro x y l e u
        exact div_nonneg (sub_nonneg.mpr e.le) (pos x y l e u).le
      · intro x y z l e f u
        rw [q_inv,q_inv]
        exact inv_anti₀ (slope x y l e (f.le.trans u)) (inc x y z l e f u)
    exact (H.bound ab).trans (le_of_eq (by rw [abs_of_pos (inv_pos.mpr p),abs_zero]; ring))
  · have slope (x y : ℝ) (hx : a ≤ x) (lt : x < y) (hy : y ≤ b) :
        sec ψ x y < 0 := (h x y hx lt hy).trans_lt (neg_neg_of_pos p)
    have neg (x y : ℝ) (hx : a ≤ x) (lt : x < y) (hy : y ≤ b) :
        ψ y - ψ x < 0 := by
      simpa only [zero_mul] using (div_lt_iff₀ (sub_pos.mpr lt)).mp (slope x y hx lt hy)
    have H : Mesh ψ a b (-D⁻¹) 0 := by
      refine ⟨m, Or.inr ?_, fun x y l e u => (neg x y l e u).ne, ?_, ?_, ?_⟩
      · intro x hx y hy xy
        rcases xy.eq_or_lt with rfl|lt
        · exact le_rfl
        exact (sub_neg.mp (neg x y hx.1 lt hy.2)).le
      · intro x y l e u
        exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr e.le) (neg x y l e u).le
      · intro x y l e u
        rw [q_inv,neg_inv]
        exact (inv_le_inv_of_neg (neg_neg_of_pos p) (slope x y l e u)).mpr (h x y l e u)
      · intro x y z l e f u
        rw [q_inv,q_inv]
        exact (inv_le_inv_of_neg (slope y z (l.trans e.le) f u)
          (slope x y l e (f.le.trans u))).mpr (inc x y z l e f u)
    exact (H.bound ab).trans (le_of_eq (by
      rw [abs_neg,abs_of_pos (inv_pos.mpr p),abs_zero]; ring))

theorem profile_bound (m : Measurable φ) (ab : a ≤ b) (p : 0 < D) (pk : 0 < k)
    (cv : ConvexOn ℝ (Icc a b) φ) (gap : Separated φ a b t D) :
    ‖profileWave (Icc a b) φ k t‖ ≤ 2 / D := by
  let ψ := fun x => k * (φ x - t*x)
  have f : Measurable ψ := measurable_const.mul (m.sub (measurable_const.mul measurable_id))
  have slope (x y : ℝ) (e : x < y) : sec ψ x y = k * (sec φ x y - t) := by
    have nz := (sub_pos.mpr e).ne'
    unfold sec ψ
    field_simp
    ring
  have g : Separated ψ a b 0 (k * D) := by
    rcases gap with h|h
    · left
      intro x y l e u
      rw [slope x y e, zero_add]
      exact mul_le_mul_of_nonneg_left (by linarith [h x y l e u]) pk.le
    · right
      intro x y l e u
      rw [slope x y e, zero_sub, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith [h x y l e u]) pk.le
  have est := first_derivative f ab (mul_pos pk p) (by
    intro x y z l e w u
    rw [slope x y e,slope y z w]
    have h := cv.slope_mono_adjacent ⟨l,e.le.trans (w.le.trans u)⟩
      ⟨l.trans (e.le.trans w.le),u⟩ e w
    exact mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl) pk.le) g
  rw [integral, norm_mul, norm_neg, Complex.norm_I, one_mul, intervalIntegral.integral_of_le ab,
    ← integral_Icc_eq_integral_Ioc] at est
  have id (x : ℝ) : Complex.exp (↑(k*(t*x-φ x)) * Complex.I) = E (ψ x) := by
    rw [E, show -ψ x = k*(t*x-φ x) by unfold ψ; ring]
  unfold profileWave
  simp_rw [id]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pk]
  exact (mul_le_mul_of_nonneg_left est pk.le).trans (le_of_eq (by field_simp))

end Matheron.Contact.Oscillation
