import TentRepresentation
import LogRegion

/-! Transform the affine endpoint terms and each of the positive tents
on the unit interval. -/
open MeasureTheory Set Filter
noncomputable section
namespace Matheron.Contact

def unitTransform (z : ℂ) (L : ℝ → ℝ) :=
  z^2 * ∫ t in Ioc (0:ℝ) 1, (L t : ℂ)*decay z t

variable {z : ℂ} {s : ℝ}

theorem unit_linear (hz : 0 < z.re) :
    unitTransform z (fun t => t) = 1 - (1+z)*decay z 1 := by
  have nz : z ≠ 0 := by intro e; simp [e] at hz
  have int : IntegrableOn (fun t : ℝ => Complex.ofReal (min t 1)*decay z t) (Ioi 0) := by
    refine (decay_integrable hz).norm.mono' (by unfold decay; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t pt
    have p : 0 < t := pt
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (le_min p.le zero_le_one)]
    exact mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _)
  have tail : (∫ t in Ioi (1:ℝ), Complex.ofReal (min t 1)*decay z t) = decay z 1/z := by
    have e : (∫ t in Ioi (1:ℝ), Complex.ofReal (min t 1)*decay z t) =
        ∫ t in Ioi (1:ℝ), decay z t := setIntegral_congr_fun measurableSet_Ioi
      (fun t ht => by rw [min_eq_right (le_of_lt ht),Complex.ofReal_one,one_mul])
    rw [e]
    unfold decay
    rw [integral_exp_mul_complex_Ioi (by simpa using hz : (-z).re < 0),neg_div_neg_eq]
  have e : (∫ t in Ioc (0:ℝ) 1, (t:ℂ)*decay z t) =
      ∫ t in Ioc (0:ℝ) 1, Complex.ofReal (min t 1)*decay z t :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [min_eq_left ht.2]
  unfold unitTransform
  rw [e,← Ioi_sdiff_Ioi,setIntegral_sdiff measurableSet_Ioi int (Ioi_subset_Ioi zero_le_one),
    tail,mul_sub,laplace_hinge hz zero_le_one]
  rw [show Complex.exp (-(↑(1:ℝ):ℂ)*z) = decay z 1 by simp [decay]]
  field_simp
  ring

theorem unit_reverse (hz : 0 < z.re) :
    unitTransform z (fun t => 1-t) = z-1+decay z 1 := by
  have nz : z ≠ 0 := by intro e; simp [e] at hz
  have c : (∫ t in Ioc (0:ℝ) 1, decay z t) = (decay z 1-1)/(-z) := by
    unfold decay
    rw [← intervalIntegral.integral_of_le zero_le_one,integral_exp_mul_complex (neg_ne_zero.mpr nz),
      Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  have e := unit_linear hz
  unfold unitTransform at e ⊢
  simp_rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul]
  have i : IntegrableOn (decay z) (Ioc 0 1) :=
    (show Continuous (decay z) by unfold decay; fun_prop).integrableOn_Ioc
  have j : IntegrableOn (fun t : ℝ => (t:ℂ)*decay z t) (Ioc 0 1) :=
    (show Continuous (fun t : ℝ => (t:ℂ)*decay z t) by unfold decay; fun_prop).integrableOn_Ioc
  rw [integral_sub i j,c,mul_sub,e]
  field_simp
  ring

private theorem tent_eq {t : ℝ} (ps : 0 ≤ s) (ht : t ∈ Ioc (0:ℝ) 1) :
    tent s t = (1+s)*min t (s/(1+s)) - s*min t 1 := by
  rw [tent,min_eq_left ht.2,mul_min_of_nonneg _ _ (by positivity),mul_div_cancel₀ _ (by positivity)]
  rcases le_total t (s*(1-t)) with le | le
  · rw [min_eq_left le,min_eq_left (by linarith : (1+s)*t ≤ s)]
    ring
  · rw [min_eq_right le,min_eq_right (by linarith : s ≤ (1+s)*t)]
    ring

theorem unit_tent (hz : 0 < z.re) (ps : 0 ≤ s) :
    unitTransform z (tent s) =
      (1+s:ℂ)*(1 - decay z (s/(1+s))) - s*(1 - decay z 1) := by
  let H (a t : ℝ) := Complex.ofReal (min t a)*decay z t
  have int (a : ℝ) (pa : 0 ≤ a) : IntegrableOn (H a) (Ioi 0) := by
    refine ((decay_integrable hz).norm.const_mul a).mono' (by unfold H decay; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t pt
    unfold H
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (le_min (le_of_lt pt) pa)]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
  let a := s/(1+s)
  have pa : 0 ≤ a := by unfold a; positivity
  have sa : a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have id : (1+s)*a = s := mul_div_cancel₀ _ (by positivity)
  have eq : (∫ t in Ioc (0:ℝ) 1, (tent s t:ℂ)*decay z t) =
      ∫ t in Ioi (0:ℝ), (1+s:ℂ)*H a t - (s:ℂ)*H 1 t := by
    rw [← Ioi_sdiff_Ioi,← integral_indicator (measurableSet_Ioi.diff measurableSet_Ioi),
      ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    rcases le_or_gt t 0 with le | pt
    · have h : t ∉ Ioi (0:ℝ) := not_lt.mpr le
      rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) \ Ioi 1 from fun hx => h hx.1),indicator_of_notMem h]
    rcases le_or_gt t 1 with le | big
    · rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) \ Ioi 1 from ⟨pt,not_lt.mpr le⟩),
        indicator_of_mem (show t ∈ Ioi (0:ℝ) from pt),tent_eq ps ⟨pt,le⟩]
      unfold H a
      push_cast
      ring
    · rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) \ Ioi 1 from fun hx => hx.2 big),
        indicator_of_mem (show t ∈ Ioi (0:ℝ) from pt)]
      unfold H
      rw [min_eq_right (sa.trans big.le),min_eq_right big.le,← mul_assoc,← Complex.ofReal_one,
        ← Complex.ofReal_add,← Complex.ofReal_mul,id,Complex.ofReal_one,one_mul,sub_self]
  have cut (r : ℝ) (p : 0 ≤ r) :
      z^2 * (∫ t in Ioi (0:ℝ), H r t) = 1 - decay z r := by
    unfold H
    rw [laplace_hinge hz p,decay,neg_mul,neg_mul,mul_comm (r:ℂ) z]
  unfold unitTransform
  rw [eq,integral_sub ((int a pa).const_mul _) ((int 1 zero_le_one).const_mul _),
    integral_const_mul,integral_const_mul,mul_sub,mul_left_comm (z^2) (1+s:ℂ),
    mul_left_comm (z^2) (s:ℂ),cut a pa,cut 1 zero_le_one]

end Matheron.Contact
