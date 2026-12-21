import FirstRows
import JetBound

/-! The two iterated contact limits use the original factorization,
without any change of normalization between the two orders. -/
open Set Filter Polynomial
open scoped Topology
noncomputable section
namespace Matheron.Liu
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {K L : Set E} {f g Z W : V → ℂ} {i j : V} {p q : E} {d l : ℕ}
    {P Q : ℂ → ℂ[X]} {w : V}

private theorem top_limit (ag : Along g j l) (A : ℝ → ℂ) (v : ℝ → V) (R : ℂ[X])
    (deg : R.natDegree ≤ l)
    (lim : ∀ a : ℂ, Tendsto (fun s => A s * g (v s + a • j)) atTop (𝓝 (R.eval a))) :
    Tendsto (fun s => A s * reversedJet g j l 0 (v s)) atTop (𝓝 (R.coeff l)) := by
  let B := Finset.range (l+1)
  have sm : R.degree < ↑B.card := by
    refine degree_le_natDegree.trans_lt ?_
    rw [show B.card = l+1 from Finset.card_range _]
    exact_mod_cast Nat.lt_succ_of_le deg
  have inj : InjOn (Nat.cast : ℕ → ℂ) (B : Set ℕ) := Nat.cast_injective.injOn
  have eq := congrArg (fun r : ℂ[X] => r.coeff l) (Lagrange.eq_interpolate inj sm)
  simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul] at eq
  rw [eq]
  refine (tendsto_finsetSum B fun r _ =>
    (lim (r:ℂ)).mul_const ((Lagrange.basis B (Nat.cast : ℕ → ℂ) r).coeff l)).congr (fun s => ?_)
  rw [interpolate_jet ag, Finset.mul_sum]
  simp only [B,mul_assoc]

/-- Divide the first contact transform by the original real transform
on the second axis. The second row determines the missing leading jet. -/
theorem TiltRow.weighted_limit (row : TiltRow K f g p q i j d l w Z P)
    (other : TiltRow K g f q p j i l d w W Q) (ag : Along (recentered g q) j l) (z : ℂ)
    {weight : ℝ → ℂ} {u : ℂ}
    (scale : Tendsto (fun t : ℝ => weight t * revSum (P z).coeff d t⁻¹) atTop (𝓝 u)) :
    Tendsto (fun t : ℝ => weight t * (Z ((t:ℂ) • i + z • w) * Complex.exp (-(z • w) (p+q)) /
      exponentialTransform K ((t:ℂ) • i))) atTop (𝓝 (u * (Q z).coeff l)) := by
  let m (t : ℝ) := (t:ℂ) • i
  let v (t : ℝ) := m t + z • w
  let A (t : ℝ) := (t:ℂ)^d * Complex.exp (m t (p+q)) / exponentialTransform K (m t)
  have h := top_limit ag A v (Q z) (other.degree z) (fun a =>
    (other.limit a z).congr (fun t => by
      change (t:ℂ)^d * Complex.exp (m t (q+p)) / exponentialTransform K (m t) *
        recentered g q (a • j + z • w + m t) = _
      rw [add_comm q p,add_comm _ (m t),← add_assoc,add_right_comm (m t)]))
  refine (scale.mul h).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have ep : Complex.exp (-(z • w) (p+q)) =
      Complex.exp (-(v t (p+q))) * Complex.exp (m t (p+q)) := by
    rw [← Complex.exp_add]
    simp only [v,add_apply]
    congr 1
    ring
  have r : Z (v t) * Complex.exp (-(v t (p+q))) =
      reversedJet (recentered g q) j l 0 (v t) * (P z).eval (t:ℂ) := row.product _ _
  have e : revSum (P z).coeff d t⁻¹ * (t:ℂ)^d = (P z).eval (t:ℂ) := by
    rw [revSum_recover _ _ ht.ne',eval_eq_sum_range' (Nat.lt_succ_of_le (row.degree z))]
  change weight t * revSum (P z).coeff d t⁻¹ * (A t * _) =
    weight t * (Z (v t) * Complex.exp (-(z • w) (p+q)) / exponentialTransform K (m t))
  rw [ep,← mul_assoc (Z (v t)),r,← e]
  unfold A
  ring

theorem TiltRow.paired_limit (row : TiltRow K f g p q i j d l w Z P)
    (other : TiltRow K g f q p j i l d w W Q) (ag : Along (recentered g q) j l) (z : ℂ) :
    Tendsto (fun t : ℝ => Z ((t:ℂ) • i + z • w) * Complex.exp (-(z • w) (p+q)) /
      exponentialTransform K ((t:ℂ) • i)) atTop (𝓝 ((P z).coeff d * (Q z).coeff l)) := by
  have c : Continuous (revSum (P z).coeff d) := by unfold revSum; fun_prop
  have b := (c.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [revSum_zero] at b
  simpa only [one_mul] using row.weighted_limit other ag z (weight := fun _ => 1)
    (u := (P z).coeff d) (by simpa only [one_mul,Function.comp_def] using b)

theorem Factorization.paired_rows (fact : Factorization K L f g) (hK : Body K)
    (ri : ∃ y, i = axis y) (rj : ∃ y, j = axis y)
    (af : Along (recentered f p) i d) (ag : Along (recentered g q) j l)
    (nf : lineJet (recentered f p) d i 0 ≠ 0) (ng : lineJet (recentered g q) l j 0 ≠ 0)
    (w : V) (first : ∀ v, Tendsto (fun t => shiftedTilt K j t v) atTop (𝓝 (Z v)))
    (second : ∀ v, Tendsto (fun t => shiftedTilt K i t v) atTop (𝓝 (W v))) :
    ∃ P Q, TiltRow K f g p q i j d l w Z P ∧ TiltRow K g f q p j i l d w W Q := by
  obtain ⟨P,r⟩ := tilt_row fact.analyticA fact.analyticB fact.left hK rj af ag ng w first
  obtain ⟨Q,s⟩ := tilt_row fact.analyticB fact.analyticA
    (fun v => (fact.left v).trans (mul_comm _ _)) hK ri ag af nf w second
  exact ⟨P,Q,r,s⟩

end Matheron.Liu
