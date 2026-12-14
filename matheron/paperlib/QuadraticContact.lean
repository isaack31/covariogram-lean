import ScaleMeans

open Filter Set Metric
open scoped Topology
noncomputable section
namespace Matheron.Liu

/-- At a strict midpoint violation there is an interior point with a
strictly concave quadratic upper support. No second derivatives are used. -/
theorem quadratic_contact {φ : ℝ → ℝ} (h : Continuous φ)
    (gap : φ (-1) + φ 1 < 2 * φ 0) :
    ∃ t m c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ s : ℝ, |s| ≤ δ → φ (t+s) ≤ φ t + m*s - c*s^2 := by
  let c := (2 * φ 0 - (φ (-1) + φ 1))/4
  let b := (φ 1 - φ (-1))/2
  let G (t : ℝ) := φ t - b*t + c*t^2
  have hc : 0 < c := by unfold c; linarith
  have cg : Continuous G := by unfold G; fun_prop
  have hz : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨t,ht,mx⟩ := isCompact_Icc.exists_isMaxOn ⟨_,hz⟩ cg.continuousOn
  have h0 : G 0 ≤ G t := mx hz
  have lt : -1 < t := by
    apply lt_of_le_of_ne ht.1
    intro e
    rw [← e] at h0
    unfold G b c at h0
    linarith
  have rt : t < 1 := by
    apply lt_of_le_of_ne ht.2
    intro e
    rw [e] at h0
    unfold G b c at h0
    linarith
  refine ⟨t,b-2*c*t,c,min (t+1) (1-t),hc,lt_min (by linarith) (by linarith),?_⟩
  intro s hs
  obtain ⟨l,r⟩ := le_min_iff.mp hs
  have e : t+s ∈ Icc (-1:ℝ) 1 :=
    ⟨by linarith [(abs_le.mp l).1], by linarith [(abs_le.mp r).2]⟩
  have z : G (t+s) ≤ G t := mx e
  unfold G at z
  linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : C(E,ℝ)}

/-- In reciprocal coordinates the positive quadratic error has compact support. -/
theorem compact_error (scale : ∀ t : ℝ, 0 < t → ∀ u, a (t • u) = t * a u)
    (x y : E) {m c δ : ℝ} (hd : 0 < δ)
    (upper : ∀ s : ℝ, |s| ≤ δ → a (x + s • y) ≤ a x + m*s - c*s^2) :
    ∃ (e : ℝ → ℝ) (M : ℝ), Continuous e ∧ (∀ t, ‖e t‖ ≤ M) ∧
      (∀ t, δ⁻¹ ≤ |t| → e t = 0) ∧ ∀ t : ℝ, t ≠ 0 →
      2 * t^2 * a (x + t⁻¹ • y) ≤ 2 * t^2 * a x + 2*t*m - 2*c + e t := by
  let e (t : ℝ) := max (2 * a (t^2 • x + t • y) - (2 * t^2 * a x + 2*t*m - 2*c)) 0
  have he : Continuous e := by
    unfold e
    fun_prop
  have id (t : ℝ) (ht : t ≠ 0) : a (t^2 • x + t • y) = t^2 * a (x + t⁻¹ • y) := by
    rw [← scale (t^2) (sq_pos_of_ne_zero ht),smul_add,smul_smul,
      show t^2 * t⁻¹ = t by field_simp]
  have zero (t : ℝ) (ht : δ⁻¹ ≤ |t|) : e t = 0 := by
    have nt : t ≠ 0 := abs_pos.mp ((inv_pos.mpr hd).trans_le ht)
    have small : |t⁻¹| ≤ δ := by
      rw [abs_inv,inv_le_comm₀ (abs_pos.mpr nt) hd]
      exact ht
    apply max_eq_right
    rw [id t nt]
    have b := mul_le_mul_of_nonneg_left (upper _ small) (sq_nonneg t)
    have eq : t^2 * (a x + m*t⁻¹ - c*(t⁻¹)^2) = t^2 * a x + m*t - c := by
      field_simp
    rw [eq] at b
    linarith
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := -δ⁻¹) (b := δ⁻¹)).exists_bound_of_continuousOn
    he.continuousOn
  refine ⟨e,max M 0,he,?_,zero,?_⟩
  · intro t
    rcases le_total δ⁻¹ |t| with h|h
    · rw [zero _ h,norm_zero]
      exact le_max_right _ _
    exact (hM t (abs_le.mp h)).trans (le_max_left _ _)
  · intro t nt
    apply sub_le_iff_le_add'.mp
    unfold e
    rw [id t nt,← mul_assoc]
    exact le_max_left _ _

end Matheron.Liu
