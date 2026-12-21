import InclinedCuts
import ConvexOscillation

/-! Average two hard cuts separated by half a period. The two boundary
terms cancel up to a difference of sublevel lengths. -/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace Matheron.Contact

def sharpWave (J : Set ℝ) (φ : ℝ → ℝ) (b t R : ℝ) : ℂ :=
  profileWave (tiltCut J φ t R) φ b t -
    b * (volume.real (tiltCut J φ t R) : ℂ) * Complex.exp (↑(-(b*R)) * Complex.I)

def pairedWave (J : Set ℝ) (φ : ℝ → ℝ) (b R t : ℝ) : ℂ :=
  (sharpWave J φ b t R + sharpWave J φ b t (R + π/b)) / 2

namespace SupportedPhase
variable (p : SupportedPhase) {t R b D : ℝ} {n : ℕ}

theorem tilt_error (cl : p.ClosedCuts) (h : p.covers n t R)
    (d : 0 < D) (hb : 0 < b) (gap : |t|+D ≤ (n:ℝ)^3) :
    ‖profileWave (tiltCut p.domain p.φ t R) p.φ b t - p.H b t‖ ≤ 8 / D := by
  obtain ⟨l,r,lr,e⟩ := p.tilt_interval cl ⟨_,h.1⟩
  have hl := h.1
  have hr := h.2
  rw [e] at hl hr ⊢
  have sub : Icc l r ⊆ p.domain := fun x hx =>
    (show x ∈ tiltCut p.domain p.φ t R from e.symm ▸ hx).1
  have z := p.outer_error (sub (left_mem_Icc.mpr lr)) (sub (right_mem_Icc.mpr lr))
    hl.1 hr.2 d hb gap
  have w := p.error d hb gap
  rw [norm_sub_rev] at w
  rw [← dist_eq_norm] at z w ⊢
  exact (dist_triangle _ _ _).trans
    ((add_le_add z w).trans (le_of_eq (by ring)))

theorem paired_error (cl : p.ClosedCuts) (h : p.covers n t R)
    (d : 0 < D) (hb : 0 < b) (gap : |t|+D ≤ (n:ℝ)^3) :
    ‖pairedWave p.domain p.φ b R t - p.H b t‖ ≤ (8+π)/D := by
  let L := fun s => volume.real (tiltCut p.domain p.φ t s)
  let F := fun s => profileWave (tiltCut p.domain p.φ t s) p.φ b t
  let y := R + π/b
  let z := Complex.exp (↑(-(b*R)) * Complex.I)
  have flip : Complex.exp (↑(-(b*y)) * Complex.I) = -z := by
    have e : -(b*y) = -(b*R) + -π := by
      unfold y
      rw [mul_add,mul_div_cancel₀ _ hb.ne',neg_add]
    rw [e,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.ofReal_neg π,neg_mul,
      Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg,inv_one,mul_neg_one]
  have bd : ‖(b : ℂ) * ↑(L y-L R) * z‖ ≤ 2*π/D := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,
      Complex.norm_real,Real.norm_eq_abs,show ‖z‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
      mul_one]
    have w := p.tilt_width cl h (div_pos pi_pos hb) d gap
    refine (mul_le_mul_of_nonneg_left w hb.le).trans (le_of_eq ?_)
    field_simp
  have eq : pairedWave p.domain p.φ b R t - p.H b t =
      ((F R - p.H b t) + (F y - p.H b t) + b * (↑(L y-L R) : ℂ) * z) / 2 := by
    unfold pairedWave sharpWave
    rw [flip,Complex.ofReal_sub]
    change (F R - b * (L R : ℂ) * z + (F y - b * (L y : ℂ) * -z)) / 2 - _ = _
    ring
  rw [eq,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  have e := p.tilt_error cl h d hb gap
  have f := p.tilt_error cl (covers.more p h (div_pos pi_pos hb).le) d hb gap
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add e f)) bd).trans (le_of_eq (by ring)))

end SupportedPhase

theorem ClosedPhase.paired_limit {J : Set ℝ} {φ : ℝ → ℝ} {b : ℝ} {A : ℝ → ℂ}
    (p : ClosedPhase J φ) (hb : 0 < b) (f : ImproperProfile J φ b A) (T : ℝ) :
    TendstoUniformlyOn (pairedWave J φ b) A atTop (Icc (-T) T) := by
  rw [f.unique (p.supported.improper hb)]
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let D := (9+π)/ε
  have d : 0 < D := by unfold D; positivity
  obtain ⟨n,hn⟩ := (SupportedPhase.eventually_large (T+D)).exists
  filter_upwards [p.supported.covers_large n T] with R cover t ht
  rw [dist_comm,dist_eq_norm]
  exact (p.supported.paired_error p.supported_closed (cover t (abs_le.mpr ht))
    d hb ((add_le_add (abs_le.mpr ht) le_rfl).trans hn)).trans_lt
    ((div_lt_iff₀ d).mpr (by unfold D; rw [mul_div_cancel₀ _ hε.ne']; linarith))

end Matheron.Contact
