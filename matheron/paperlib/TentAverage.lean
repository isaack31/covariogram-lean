import TentBounds

/-! A logarithmic zero exclusion region for the Laplace transform
of any nonnegative concave function on the open unit interval. -/
open MeasureTheory Set Filter
noncomputable section
namespace Matheron.Contact

variable {z : ℂ}

private theorem tent_integral (P : CurvatureProfile) [SFinite P.κ] (hz : 0 < z.re) :
    IntegrableOn (fun t => Complex.ofReal (∫ s, tent s t ∂P.κ) * decay z t) (Ioc 0 1) ∧
    Integrable (fun s => (unitTransform z (tent s)).re) P.κ ∧
    (unitTransform z (fun t => ∫ s, tent s t ∂P.κ)).re =
      ∫ s, (unitTransform z (tent s)).re ∂P.κ := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let F (t s : ℝ) := Complex.ofReal (tent s t) * decay z t
  have int : Integrable (Function.uncurry F) (ν.prod P.κ) := by
    have d : Integrable (decay z) ν :=
      (decay_integrable hz).mono_set (fun _ h => h.1)
    have ct : Continuous (Function.uncurry F) := by
      unfold Function.uncurry F tent decay
      fun_prop
    refine (d.norm.mul_prod P.moment).mono' ct.aestronglyMeasurable ?_
    have tpos : ∀ᵐ p : ℝ × ℝ ∂ν.prod P.κ, p.1 ∈ Ioc (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have spos : ∀ᵐ p : ℝ × ℝ ∂ν.prod P.κ, 0 ≤ p.2 := Measure.quasiMeasurePreserving_snd.ae P.support
    filter_upwards [tpos,spos] with p ht hs
    have pos : 0 ≤ tent p.2 p.1 := le_min ht.1.le (mul_nonneg hs (sub_nonneg.mpr ht.2))
    have top : tent p.2 p.1 ≤ min 1 p.2 := min_le_min ht.2
      (mul_le_of_le_one_right hs (sub_le_self _ ht.1.le))
    change ‖Complex.ofReal (tent p.2 p.1) * decay z p.1‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos,mul_comm]
    exact mul_le_mul_of_nonneg_left top (norm_nonneg _)
  have eq (t : ℝ) : (∫ s, F t s ∂P.κ) = Complex.ofReal (∫ s, tent s t ∂P.κ)*decay z t := by
    unfold F
    rw [integral_mul_const,integral_complex_ofReal]
  refine ⟨int.integral_prod_left.congr (Eventually.of_forall eq),?_⟩
  have swap := integral_integral_swap (f := F) int
  simp_rw [eq] at swap
  let J (s : ℝ) := unitTransform z (tent s)
  have ji : Integrable J P.κ := int.integral_prod_right.const_mul (z^2)
  have rep : unitTransform z (fun t => ∫ s, tent s t ∂P.κ) = ∫ s, J s ∂P.κ := by
    change z^2 * (∫ t, Complex.ofReal (∫ s, tent s t ∂P.κ)*decay z t ∂ν) = _
    rw [swap,← integral_const_mul]
    rfl
  have re : (∫ s, (J s).re ∂P.κ) = (∫ s, J s ∂P.κ).re := integral_re ji
  exact ⟨ji.re,by rw [rep]; exact re.symm⟩

theorem unit_decomposition {L : ℝ → ℝ} (P : CurvatureProfile) [SFinite P.κ]
    (rep : ∀ t ∈ Ioo (0:ℝ) 1, L t = P.m*(1-t) + P.b*t + ∫ s, tent s t ∂P.κ)
    (hz : 0 < z.re) :
    IntegrableOn (fun t => (L t:ℂ)*decay z t) (Ioc 0 1) ∧
    Integrable (fun s => (unitTransform z (tent s)).re) P.κ ∧
    (unitTransform z L).re = P.m*(unitTransform z (fun t => 1-t)).re +
      P.b*(unitTransform z (fun t => t)).re + ∫ s, (unitTransform z (tent s)).re ∂P.κ := by
  obtain ⟨int,ji,jr⟩ := tent_integral P hz
  let A (t : ℝ) := Complex.ofReal (1-t) * decay z t
  let B (t : ℝ) := (t:ℂ) * decay z t
  let R (t : ℝ) := Complex.ofReal (∫ s, tent s t ∂P.κ) * decay z t
  have ia : IntegrableOn A (Ioc 0 1) :=
    (show Continuous A by unfold A decay; fun_prop).integrableOn_Ioc
  have ib : IntegrableOn B (Ioc 0 1) :=
    (show Continuous B by unfold B decay; fun_prop).integrableOn_Ioc
  have ir : IntegrableOn R (Ioc 0 1) := int
  have eq : (fun t => (L t:ℂ) * decay z t) =ᵐ[volume.restrict (Ioc (0:ℝ) 1)]
      (fun t => (P.m:ℂ)*A t + (P.b:ℂ)*B t + R t) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    unfold A B R
    rw [rep t ht,Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul]
    ring
  have sum : IntegrableOn (fun t => (P.m:ℂ)*A t + (P.b:ℂ)*B t) (Ioc 0 1) :=
    (ia.const_mul _).add (ib.const_mul _)
  refine ⟨(sum.add ir).congr eq.symm,ji,?_⟩
  have e : unitTransform z L =
      (P.m:ℂ)*unitTransform z (fun t => 1-t) + (P.b:ℂ)*unitTransform z (fun t => t) +
        unitTransform z (fun t => ∫ s, tent s t ∂P.κ) := by
    unfold unitTransform
    rw [integral_congr_ae eq,integral_add sum ir,integral_add (ia.const_mul _) (ib.const_mul _),
      integral_const_mul,integral_const_mul]
    unfold A B R
    ring
  rw [e,Complex.add_re,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,jr]

theorem log_region_bound {L : ℝ → ℝ} (cc : ConcaveOn ℝ (Ioo 0 1) L)
    (nn : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ L t) (hz : LogRegion z) :
    L (1/2) ≤ z.re * (unitTransform z L).re := by
  obtain ⟨P,sf,mid,rep⟩ := tent_representation cc nn
  obtain ⟨_,ji,e⟩ := unit_decomposition P rep hz.pos
  have le := integral_mono_ae P.moment (ji.const_mul (2*z.re))
    (P.support.mono fun _ ps => (hz.tent ps).1)
  rw [integral_const_mul] at le
  rw [e]
  rw [CurvatureProfile.height,mul_one] at mid
  linarith only [mid,le,mul_le_mul_of_nonneg_left hz.affine.1.1 P.base,
    mul_le_mul_of_nonneg_left hz.affine.1.2 P.slope]

theorem log_region_comparison {L : ℝ → ℝ} (cc : ConcaveOn ℝ (Ioo 0 1) L)
    (nn : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ L t) (hz : LogRegion z) :
    3*(unitTransform z.re L).re ≤ 4*(unitTransform z L).re := by
  obtain ⟨P,sf,_,rep⟩ := tent_representation cc nn
  obtain ⟨_,ji,e⟩ := unit_decomposition P rep hz.pos
  obtain ⟨_,xi,f⟩ := unit_decomposition P rep hz.real.pos
  have le := integral_mono_ae (xi.const_mul 3) (ji.const_mul 4)
    (P.support.mono fun _ ps => (hz.tent ps).2)
  rw [integral_const_mul,integral_const_mul] at le
  rw [e,f]
  linarith only [le,mul_le_mul_of_nonneg_left hz.affine.2.1 P.base,
    mul_le_mul_of_nonneg_left hz.affine.2.2 P.slope]

end Matheron.Contact
