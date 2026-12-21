import CompactPoles
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A polynomial of degree at most m gives a positive measure of
mass m. Each linear factor contributes one unit, and any unused
degree is placed on the boundary of the disk. -/
open Set MeasureTheory Metric Polynomial
open scoped NNReal ENNReal
noncomputable section
namespace Matheron.Contact

theorem projectPole_surjective : Function.Surjective projectPole := by
  rintro (w | ⟨⟩)
  · let r := Real.sqrt (1 + ‖w‖ ^ 2)
    have hr : 0 < r := by unfold r; positivity
    have sq : r ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hn : ‖w / (r : ℂ)‖ = ‖w‖ / r := by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
    have hd : ‖w / (r : ℂ)‖ ≤ 1 := by
      rw [hn,div_le_iff₀ hr,one_mul]
      nlinarith [norm_nonneg w]
    let v : PoleDisk := ⟨w / (r : ℂ),mem_closedBall_zero_iff.mpr hd⟩
    have hv : height v = r⁻¹ := by
      change Real.sqrt (1 - ‖w / (r : ℂ)‖ ^ 2) = r⁻¹
      rw [hn]
      have e : 1 - (‖w‖ / r) ^ 2 = (r⁻¹) ^ 2 := by
        field_simp
        nlinarith only [sq]
      rw [e,Real.sqrt_sq (by positivity)]
    refine ⟨v,?_⟩
    rw [projectPole,hv,ite_eq_right (inv_ne_zero hr.ne'),Complex.ofReal_inv,div_inv_eq_mul]
    exact congrArg Sum.inl (div_mul_cancel₀ w (Complex.ofReal_ne_zero.mpr hr.ne'))
  · let v : PoleDisk := ⟨1,mem_closedBall_zero_iff.mpr (by simp)⟩
    exact ⟨v,by simp [projectPole,height,v]⟩

private def RootData (m : ℕ) (Q : Polynomial ℂ) : Prop :=
  ∃ (μ : Measure PoleDisk) (a : ℝ), μ univ = (m:ℝ≥0∞) ∧
    ∀ z r, 0 < r → ∃ f : ℝ → ℝ, Integrable f angleLaw ∧
      (∀ᵐ θ ∂angleLaw, Real.exp (f θ) = ‖Q.eval (circleMap z r θ)‖) ∧
      (∫ θ, f θ ∂angleLaw) = a + ∫ w, diskKernel z r w ∂μ ∧
      ‖Q.eval z‖ ≤ Real.exp (a + ∫ w, diskKernel z r w ∂μ)

private theorem constant_roots (m : ℕ) {c : ℂ} (nz : c ≠ 0) : RootData m (C c) := by
  obtain ⟨w,hw⟩ := projectPole_surjective (Sum.inr ())
  refine ⟨(m:ℝ≥0∞) • Measure.dirac w,Real.log ‖c‖,by simp,?_⟩
  intro z r hr
  refine ⟨fun _ => Real.log ‖c‖,integrable_const _,?_,?_,?_⟩
  · simp [Real.exp_log (norm_pos_iff.mpr nz)]
  · rw [integral_smul_measure,integral_dirac,diskKernel_eq z hr,hw]
    simp [poleKernel,Measure.real]
  · rw [integral_smul_measure,integral_dirac,diskKernel_eq z hr,hw]
    simp [poleKernel,Real.exp_log (norm_pos_iff.mpr nz)]

private theorem add_root {m : ℕ} (u : ℂ) {Q : Polynomial ℂ} (h : RootData m Q) :
    RootData (m+1) ((X-C u)*Q) := by
  obtain ⟨μ,a,mass,mean⟩ := h
  have : IsFiniteMeasure μ := ⟨by rw [mass]; exact ENNReal.natCast_lt_top m⟩
  obtain ⟨w,hw⟩ := projectPole_surjective (Sum.inl u)
  let c := Real.log (Real.sqrt (1 + ‖u‖^2))
  refine ⟨μ + Measure.dirac w,a+c,by simp [mass],?_⟩
  intro z r hr
  obtain ⟨f,int,eq,av,le⟩ := mean z r hr
  obtain ⟨ik,ak⟩ := pole_single z hr (Sum.inl u)
  have plus : a+c + (∫ p, diskKernel z r p ∂(μ + Measure.dirac w)) =
      (a + ∫ p, diskKernel z r p ∂μ) + (c + poleKernel z r (Sum.inl u)) := by
    have it := (diskKernel_cont z hr).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _ : HasCompactSupport (diskKernel z r)) (μ := μ)
    rw [integral_add_measure it (integrable_dirac (by simp)),integral_dirac,diskKernel_eq z hr,hw]
    ring
  refine ⟨fun θ => f θ + (c + poleKernel (circleMap z r θ) 0 (Sum.inl u)),
    int.add ((integrable_const c).add ik),?_,?_,?_⟩
  · filter_upwards [eq,angleLaw_avoid z hr (countable_singleton u)] with θ hθ avoid
    have pos : 0 < dist (circleMap z r θ) u := dist_pos.mpr avoid
    rw [Real.exp_add,hθ,eval_mul,eval_sub,eval_X,eval_C,norm_mul,mul_comm]
    simp only [poleKernel,Sum.elim_inl,max_eq_right pos.le,c,add_sub_cancel,
      Real.exp_log pos,← dist_eq_norm]
  · have ic : Integrable (fun θ => c + poleKernel (circleMap z r θ) 0 (Sum.inl u))
        angleLaw := (integrable_const c).add ik
    rw [integral_add int ic,av,integral_add (integrable_const c) ik,
      integral_const,show angleLaw.real univ = 1 by simp [Measure.real],one_smul,ak,plus]
  · rw [plus,Real.exp_add,eval_mul,eval_sub,eval_X,eval_C,norm_mul,mul_comm]
    refine mul_le_mul le ?_ (norm_nonneg _) (Real.exp_pos _).le
    simp only [poleKernel,Sum.elim_inl,c,add_sub_cancel,
      Real.exp_log (hr.trans_le (le_max_left _ _)),← dist_eq_norm]
    exact le_max_right _ _

private theorem polynomial_roots (m : ℕ) (Q : Polynomial ℂ) (nz : Q ≠ 0)
    (bd : Q.natDegree ≤ m) : RootData m Q := by
  induction m generalizing Q with
  | zero =>
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero bd)
    rw [e]
    exact constant_roots _ (fun h => nz (e.trans (by rw [h,map_zero])))
  | succ m ih =>
    by_cases h : Q.natDegree = 0
    · have e := eq_C_of_natDegree_eq_zero h
      rw [e]
      exact constant_roots _ (fun h => nz (e.trans (by rw [h,map_zero])))
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root Q
      (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h)).ne'
    obtain ⟨R,e⟩ := dvd_iff_isRoot.mpr ha
    have nr : R ≠ 0 := fun t => nz (e.trans (by rw [t,mul_zero]))
    rw [e,natDegree_mul (X_sub_C_ne_zero a) nr,natDegree_X_sub_C] at bd
    rw [e]
    exact add_root a (ih R nr (by omega))

/-- The same measure works simultaneously at all centres and dates.
No exclusion of zeros on a circle or at its centre is required. -/
theorem polynomial_means {k d : ℕ} (hd : 0 < d) {Q : Polynomial ℂ} (nz : Q ≠ 0)
    (bd : Q.natDegree ≤ k*d) :
    ∃ p : DiskData, p.2.mass = (k:ℝ≥0) ∧ ∀ z j,
      ‖Q.eval z‖ ≤ (diskMean z j p) ^ d ∧
      ∀ u : ℝ, 0 < u →
        (∀ θ, ‖Q.eval (circleMap z (Real.exp (-(j:ℝ))) θ)‖ ≤ u ^ d) → diskMean z j p ≤ u := by
  obtain ⟨μ,a,mass,mean⟩ := polynomial_roots _ Q nz bd
  let ρ := (d : ℝ≥0∞)⁻¹ • μ
  have eq : ρ univ = (k : ℝ≥0∞) := by
    unfold ρ
    rw [smul_apply,smul_eq_mul,mass,Nat.cast_mul,mul_comm (k : ℝ≥0∞),← mul_assoc,
      ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top d),one_mul]
  have hi : IsFiniteMeasure ρ := ⟨by rw [eq]; exact ENNReal.natCast_lt_top k⟩
  let p : DiskData := (a/d,⟨ρ,hi⟩)
  refine ⟨p,?_,?_⟩
  · apply NNReal.eq
    have e := congrArg ENNReal.toReal eq
    simpa only [ENNReal.toReal_natCast,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal,
      NNReal.coe_natCast] using
      (show ((p.2 : Measure PoleDisk) univ).toReal = (k:ℝ≥0∞).toReal from e)
  intro z j
  let r := Real.exp (-(j:ℝ))
  obtain ⟨f,int,ev,avg,low⟩ := mean z r (Real.exp_pos _)
  have val : (diskMean z j p) ^ d = Real.exp (∫ θ, f θ ∂angleLaw) := by
    change Real.exp (a/d + ∫ w, diskKernel z r w ∂ρ) ^ d = _
    unfold ρ
    rw [avg,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,
      ← Real.exp_nat_mul]
    congr 1
    field_simp
  refine ⟨by rw [val,avg]; exact low,?_⟩
  intro u hu high
  have l : (∫ θ, f θ ∂angleLaw) ≤ Real.log (u^d) := by
    have e : ∀ᵐ θ ∂angleLaw, f θ ≤ Real.log (u^d) := by
      filter_upwards [ev] with θ hθ
      rw [← Real.exp_le_exp,Real.exp_log (pow_pos hu _),hθ]
      exact high θ
    simpa [Measure.real] using integral_mono_ae int (integrable_const _) e
  have bound : diskMean z j p ^ d ≤ u ^ d := by
    rw [val]
    exact (Real.exp_le_exp.mpr l).trans_eq (Real.exp_log (pow_pos hu _))
  exact le_of_pow_le_pow_left₀ hd.ne' hu.le bound

end Matheron.Contact
