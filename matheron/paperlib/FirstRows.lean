import RowDivision
import ChartLeading

/-! Recover polynomial rows of one actual factor by tilting the product
along the other axis. The leading jet may vanish away from the origin. -/
open Set Filter Polynomial Metric
open scoped Topology
noncomputable section
namespace Matheron.Liu
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {K L : Set E} {f g : V → ℂ} {i j : V} {p q : E} {d l : ℕ}

private theorem recentered_product (prodK : ∀ v, exponentialTransform K v = f v * g v) (p q : E) (v y : V) :
    recentered g q (v+y) * (recentered f p (v+y) * Complex.exp (y (p+q))) =
      exponentialTransform K (v+y) * Complex.exp (-(v (p+q))) := by
  rw [prodK,recentered,recentered]
  have e : Complex.exp (-((v+y) q)) * Complex.exp (-((v+y) p)) * Complex.exp (y (p+q)) =
      Complex.exp (-(v (p+q))) := by
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    simp only [add_apply,map_add]
    ring
  rw [← e]
  ring

/-- Retaining the tilted factor itself allows its top coefficient
to be compared with the limit taken in the opposite order. -/
structure TiltRow (K : Set E) (f g : V → ℂ) (p q : E) (i j : V) (d l : ℕ)
    (w : V) (Z : V → ℂ) (P : ℂ → ℂ[X]) : Prop where
  degree : ∀ z, (P z).natDegree ≤ d
  analytic : ∀ k, Differentiable ℂ (fun z => (P z).coeff k)
  limit : ∀ s z : ℂ, Tendsto (fun t : ℝ => let m := (t:ℂ) • j
    (t:ℂ)^l * Complex.exp (m (p+q)) / exponentialTransform K m *
      recentered f p (s • i + z • w + m)) atTop (𝓝 ((P z).eval s))
  product : ∀ s z : ℂ, let v := s • i + z • w
    Z v * Complex.exp (-(v (p+q))) = reversedJet (recentered g q) j l 0 v * (P z).eval s

/-- Only the original product is assumed to converge after tilting.
The dependence on the other horizontal variable stays polynomial and
the coefficients are entire on the transverse line. -/
theorem tilt_row (ca : AnalyticOnNhd ℂ f univ) (cb : AnalyticOnNhd ℂ g univ)
    (prodK : ∀ v, exponentialTransform K v = f v * g v) (hK : Body K)
    (real : ∃ y, j = axis y) (af : Along (recentered f p) i d)
    (ag : Along (recentered g q) j l) (nz : lineJet (recentered g q) l j 0 ≠ 0)
    (w : V) {Z : V → ℂ}
    (lim : ∀ v, Tendsto (fun t => shiftedTilt K j t v) atTop (𝓝 (Z v))) :
    ∃ P, TiltRow K f g p q i j d l w Z P := by
  obtain ⟨y,rfl⟩ := real
  let v (s z : ℂ) : V := s • i + z • w
  let m (t : ℝ) := (t:ℂ) • axis y
  let A (t : ℝ) := (t:ℂ)^l * Complex.exp (m t (p+q)) / exponentialTransform K (m t)
  let F (t : ℝ) (s z : ℂ) := A t * recentered f p (v s z + m t)
  let H (x : ℝ) (s z : ℂ) := reversedJet (recentered g q) (axis y) l x (v s z)
  let B (s z : ℂ) := Complex.exp (-(v s z (p+q)))
  let M (t : ℝ) (s z : ℂ) := shiftedTilt K (axis y) t (v s z) * B s z
  have cf := analytic_recentered ca p
  have cg := analytic_recentered cb q
  have cv (s : ℂ) : Continuous (v s) := by unfold v; fun_prop
  have ch (k : ℕ) : Continuous (lineJet (recentered g q) k (axis y)) :=
    (analytic_lineJet cg k _).continuous
  have rows (t : ℝ) (z : ℂ) : ∃ a : ℂ[X], a.natDegree ≤ d ∧ ∀ s, F t s z = a.eval s := by
    obtain ⟨a,deg,e⟩ := af.polynomial (z • w + m t)
    refine ⟨C (A t) * a,(natDegree_C_mul_le _ _).trans deg,fun s => ?_⟩
    rw [eval_mul,eval_C,← e]
    unfold F v
    rw [add_assoc,add_comm (s • i)]
  have an (t : ℝ) (s : ℂ) : Differentiable ℂ (F t s) := by
    have df : Differentiable ℂ (recentered f p) := fun x => (cf x (mem_univ _)).differentiableAt
    unfold F v
    fun_prop
  have c (s : ℂ) : Continuous (fun p : ℝ × ℂ => H p.1 s p.2) :=
    by unfold H v reversedJet revSum; fun_prop
  have a (s : ℂ) : AnalyticOnNhd ℂ (H 0 s) univ := by
    unfold H
    simp_rw [reversedJet_zero]
    intro z _
    exact analyticAt_const.mul (((analytic_lineJet cg l (axis y)) _ (mem_univ _)).comp
      (show AnalyticAt ℂ (v s) z from analyticAt_const.add (analyticAt_id.smul analyticAt_const)))
  have reg : ContinuousAt (fun s => H 0 s 0) 0 :=
    by unfold H v reversedJet revSum; fun_prop
  have unit : H 0 0 0 ≠ 0 := by
    have e : v 0 0 = 0 := by ext1 x; simp [v]
    unfold H
    rw [e,reversedJet_zero]
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) nz
  have prod : ∀ᶠ t : ℝ in atTop, ∀ s z, M t s z = H t⁻¹ s z * F t s z := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht s z
    have e : H t⁻¹ s z * (t:ℂ)^l = recentered g q (v s z + m t) := ag.recover _ ht.ne'
    unfold F A M B shiftedTilt
    change exponentialTransform K (v s z + m t) / exponentialTransform K (m t) *
      Complex.exp (-(v s z (p+q))) = _
    rw [div_mul_eq_mul_div,← recentered_product prodK,← e]
    ring
  have bd (s u : ℂ) (r : ℝ) (_ : 0 < r) :
      ∃ D, ∀ z ∈ sphere u r, ∀ t, ‖M t s z‖ ≤ D := by
    obtain ⟨D,h⟩ := shiftedTilt_bound hK y (cv s) u r
    obtain ⟨N,b⟩ := (isCompact_sphere u r).exists_bound_of_continuousOn
      (f := B s) (by unfold B; fun_prop)
    refine ⟨D*N,fun z hz t => ?_⟩
    unfold M
    rw [norm_mul]
    exact mul_le_mul (h t z hz) (b z hz) (norm_nonneg _) ((norm_nonneg _).trans (h t z hz))
  obtain ⟨P,deg,coef,e⟩ := Boundary.divide_rows rows an c a reg unit prod bd
    (Z := fun s z => Z (v s z) * B s z) (fun s z => (lim (v s z)).mul_const (B s z))
  exact ⟨P,deg,coef,fun s z => (e s z).1,fun s z => (e s z).2⟩

theorem Factorization.first_rows (fact : Factorization K L f g) (hK : Body K)
    (real : ∃ y, j = axis y) (af : Along (recentered f p) i d)
    (ag : Along (recentered g q) j l) (nz : lineJet (recentered g q) l j 0 ≠ 0)
    (w : V) {Z : V → ℂ}
    (lim : ∀ v, Tendsto (fun t => shiftedTilt K j t v) atTop (𝓝 (Z v))) :
    ∃ P : ℂ → ℂ[X], (∀ z, (P z).natDegree ≤ d) ∧
      (∀ k, Differentiable ℂ (fun z => (P z).coeff k)) ∧
      ∀ s z : ℂ, let v := s • i + z • w
        Z v * Complex.exp (-(v (p+q))) = reversedJet (recentered g q) j l 0 v * (P z).eval s := by
  obtain ⟨P,row⟩ := tilt_row fact.analyticA fact.analyticB fact.left hK real af ag nz w lim
  exact ⟨P,row.degree,row.analytic,row.product⟩

end Matheron.Liu
