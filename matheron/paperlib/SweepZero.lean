import SegmentPeriod

/-! A zero on a line annihilating the base of a prism is a nontrivial
period along its generating segment. No formula for its density is needed. -/
open Set MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {T : Set Y} {a : Y} {w : Y →L[ℝ] ℂ}

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem axial_coord (axis : ∀ z ∈ T, w z = 0) {t : ℝ} {z : Y}
    (hz : z ∈ sweep T a t) : ∃ r ∈ Icc (0:ℝ) t, w z = r • w a := by
  obtain ⟨r,hr,hz⟩ := hz
  have e := axis _ hz
  rw [map_sub,map_smul,sub_eq_zero] at e
  exact ⟨r,hr,e⟩

private theorem short_sweep (k : IsCompact T) (v : Convex ℝ T) (o : 0 ∈ T)
    (area : 0 < volume.real (sweep T a 1)) (axis : ∀ z ∈ T, w z = 0) :
    ∃ r : ℝ, 0 < r ∧ (∫ z in sweep T a r, Complex.exp (w z)) ≠ 0 := by
  have cont : Continuous (fun s : ℝ => (Complex.exp (s • w a)).re) := by fun_prop
  obtain ⟨δ,hδ,small⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const cont).mem_nhds
    (show (0:ℝ) ∈ {s : ℝ | 1/2 < (Complex.exp (s • w a)).re} by norm_num))
  let r := min (δ/2) 1
  have hr : 0 < r := lt_min (half_pos hδ) zero_lt_one
  have sub : r • sweep T a 1 ⊆ sweep T a r := by
    rintro _ ⟨z,⟨t,ht,hz⟩,rfl⟩
    refine ⟨r*t,⟨mul_nonneg hr.le ht.1,mul_le_of_le_one_right hr.le ht.2⟩,?_⟩
    rw [← smul_smul,← smul_sub]
    exact (v.starConvex o).smul_mem hz hr.le (min_le_right _ _)
  have kr := sweep_compact k a r
  have pr : 0 < volume.real (sweep T a r) := by
    refine lt_of_lt_of_le ?_ (measureReal_mono sub kr.measure_lt_top.ne)
    rw [measureReal_def,Measure.addHaar_smul_of_nonneg volume hr.le,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    exact mul_pos (pow_pos hr _) area
  have ir := w.continuous.cexp.continuousOn.integrableOn_compact (μ := volume) kr
  refine ⟨r,hr,fun zero => ?_⟩
  have re : (∫ z in sweep T a r, (Complex.exp (w z)).re) = 0 :=
    (integral_re ir).trans (congrArg Complex.re zero)
  have h : (∫ _z in sweep T a r, (1/2:ℝ)) ≤ ∫ z in sweep T a r, (Complex.exp (w z)).re := by
    refine setIntegral_mono_on (integrableOn_const kr.measure_lt_top.ne) ir.re kr.measurableSet ?_
    intro z hz
    obtain ⟨s,hs,e⟩ := axial_coord axis hz
    rw [e]
    have m : s ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,dist_zero_right,Real.norm_of_nonneg hs.1]
      exact (hs.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
    exact le_of_lt (small m)
  rw [re,setIntegral_const,smul_eq_mul] at h
  exact (mul_pos pr (by norm_num : (0:ℝ)<1/2)).not_ge h

theorem period_of_sweep_zero (k : IsCompact T) (v : Convex ℝ T) (o : 0 ∈ T)
    (area : 0 < volume.real (sweep T a 1)) (axis : ∀ z ∈ T, w z = 0)
    (zero : (∫ z in sweep T a 1, Complex.exp (w z)) = 0) :
    w a ≠ 0 ∧ Complex.exp (w a) = 1 := by
  have nz : w a ≠ 0 := by
    intro h
    have id : (∫ z in sweep T a 1, Complex.exp (w z)) = ∫ _z in sweep T a 1, (1:ℂ) := by
      refine setIntegral_congr_fun (sweep_compact k a 1).measurableSet ?_
      intro z hz
      obtain ⟨r,_,e⟩ := axial_coord axis hz
      simp [e,h]
    rw [id,setIntegral_const,Complex.real_smul,mul_one] at zero
    exact (Complex.ofReal_ne_zero.mpr area.ne') zero
  have sub : T ⊆ (LinearMap.ker w.toLinearMap : Set Y) := fun z hz => axis z hz
  have nt : LinearMap.ker w.toLinearMap ≠ ⊤ := by
    intro top
    exact nz (LinearMap.mem_ker.mp (show a ∈ LinearMap.ker w.toLinearMap by rw [top]; trivial))
  have ib : (∫ z in T, Complex.exp (w z)) = 0 :=
    setIntegral_measure_zero _ (measure_mono_null sub (Measure.addHaar_submodule volume _ nt))
  obtain ⟨r,hr,non⟩ := short_sweep k v o area axis
  have tw (s : ℝ) (z : Y) : Complex.exp (w (z+s • a)) = Complex.exp (s • w a) * Complex.exp (w z) := by
    rw [map_add,map_smul,Complex.exp_add,mul_comm]
  have e := sweep_exchange (μ := volume) k v w.continuous.cexp tw hr.le
  rw [ib,zero,sub_zero,sub_zero,mul_zero] at e
  exact ⟨nz,sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right non)⟩

end Matheron.Boundary
