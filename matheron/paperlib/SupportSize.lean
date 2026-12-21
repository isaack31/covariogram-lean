import SupportPlane
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! A contained ball bounds the excess by the width and height of
the increment, including an increment of zero horizontal width. -/
open Set MeasureTheory Metric Module
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Profile
local notation "P" => ℝ × ℝ
local instance : (volume : Measure P).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
variable {C U : Set P} {δ : ℝ}

theorem Width.size (u : Width U δ) (o : (0:P) ∈ U) :
    0 ≤ height U ∧ ∀ z ∈ U, ‖z‖ ≤ δ + height U := by
  have up : 0 ≤ supAt U 0 := by simpa using u.le_sup 0 o
  have dn : 0 ≤ supAt (-U) 0 := by simpa using u.neg.le_sup 0 (neg_mem_neg.mpr o)
  refine ⟨add_nonneg up dn,fun z hz => ?_⟩
  have f := abs_le.mpr (show z.1 ∈ Icc (-δ) δ from u.image ▸ mem_image_of_mem Prod.fst hz)
  have a : z.2 ≤ supAt U 0 := by simpa using u.le_sup 0 hz
  have b : -z.2 ≤ supAt (-U) 0 := by simpa using u.neg.le_sup 0 (neg_mem_neg.mpr hz)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (f.trans (le_add_of_nonneg_right (add_nonneg up dn)))
    ((abs_le.mpr (show -height U ≤ z.2 ∧ z.2 ≤ height U by
       unfold height; constructor <;> linarith)).trans (le_add_of_nonneg_left u.nn))

theorem Width.small (u : Width U δ) {ε : ℝ} (small : ∀ z ∈ U, ‖z‖ < ε) :
    δ < ε ∧ height U < 2 * ε := by
  obtain ⟨x,hx,ex⟩ : δ ∈ Prod.fst '' U := by rw [u.image]; exact right_mem_Icc.mpr (neg_le_self u.nn)
  have hi {A : Set P} (a : Width A δ) (bd : ∀ z ∈ A, ‖z‖ < ε) : supAt A 0 < ε := by
    obtain ⟨z,hz,eq⟩ := a.attains 0
    rw [← eq,zero_mul,zero_add]
    exact (le_abs_self z.2).trans_lt ((norm_snd_le z).trans_lt (bd z hz))
  have neg : ∀ z ∈ -U, ‖z‖ < ε := fun z hz => by simpa using small (-z) hz
  refine ⟨?_,by rw [height,two_mul]; exact add_lt_add (hi u small) (hi u.neg neg)⟩
  rw [← ex]
  exact (le_abs_self x.1).trans_lt ((norm_fst_le x).trans_lt (small x hx))

private theorem scaled_cover (k : Width C 1) {ρ d : ℝ} (pos : 0 < ρ)
    (ball : closedBall (0:P) ρ ⊆ C) (nn : 0 ≤ d) (bd : ∀ z ∈ U, ‖z‖ ≤ d) :
    C + U ⊆ (1+d/ρ) • C := by
  rw [k.convex.add_smul zero_le_one (div_nonneg nn pos.le),one_smul]
  refine Set.add_subset_add Subset.rfl ?_
  intro z hz
  rcases nn.eq_or_lt with h|h
  · have eq := norm_le_zero_iff.mp ((bd z hz).trans_eq h.symm)
    exact ⟨0,ball (mem_closedBall_self pos.le),by simp [eq]⟩
  have p := div_pos h pos
  refine ⟨(d/ρ)⁻¹ • z,ball ?_,smul_inv_smul₀ p.ne' z⟩
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),
    inv_mul_le_iff₀ p,div_mul_cancel₀ _ pos.ne']
  exact bd z hz

theorem Width.excess (k : Width C 1) (o : (0:P) ∈ interior C) :
    ∃ B > (0:ℝ), ∃ ε > (0:ℝ), ∀ (U : Set P) {δ : ℝ}, Width U δ → 0 ∈ U →
      (∀ z ∈ U, ‖z‖ < ε) → volume.real (C+U) - volume.real C ≤ B * (δ + height U) := by
  obtain ⟨ρ,pρ,ball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp o)
  have nv : 0 ≤ volume.real C := measureReal_nonneg
  refine ⟨3 * volume.real C / ρ + 1,by positivity,ρ/3,by positivity,?_⟩
  intro U δ u h small
  obtain ⟨nn,bd⟩ := u.size h
  obtain ⟨e,f⟩ := u.small small
  set d := δ + height U
  have nd : 0 ≤ d := add_nonneg u.nn nn
  have n := div_nonneg nd pρ.le
  have le : d/ρ ≤ 1 := (div_le_iff₀ pρ).mpr (by unfold d; linarith)
  have cmp := measureReal_mono (μ := volume) (scaled_cover k pρ ball nd bd)
    (k.compact.image (show Continuous (fun z : P => (1+d/ρ) • z) by fun_prop)).measure_lt_top.ne
  have vol : volume.real ((1+d/ρ) • C) = (1+d/ρ)^2 * volume.real C := by
    rw [measureReal_def,Measure.addHaar_smul_of_nonneg volume (by positivity),
      show finrank ℝ P = 2 by simp [finrank_prod],ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [vol] at cmp
  have gap := mul_nonneg (mul_nonneg n (sub_nonneg.mpr le)) nv
  simp only [div_eq_mul_inv] at cmp gap ⊢
  linarith only [cmp,gap,nd]

end Matheron.Profile
