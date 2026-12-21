import SlabDensity

/-! Convexity controls every bounded depth by one section at unit
depth. This works from either end of the slab. -/
open Set MeasureTheory Filter Real
open scoped Topology Pointwise
noncomputable section
namespace Matheron.Contact.Tangential.SlabChart

variable {A : SlabChart} {W q C L x y T : ℝ}

private theorem mix (v : A.Valid W q C L) (hy : y ∈ Icc 0 W) (pt : 1 ≤ T) (x : ℝ) :
    volume.real (section5 A.body x) ≤ T^5 *
      volume.real (section5 A.body (T⁻¹*x+(1-T⁻¹)*y)) := by
  obtain ⟨z,hz⟩ := v.spans _ hy
  have p : 0 < T := by linarith
  have h : 0 ≤ T⁻¹ := (inv_pos.mpr p).le
  have sub : ((1-T⁻¹) • z) +ᵥ (T⁻¹ • section5 A.body x) ⊆
      section5 A.body (T⁻¹*x+(1-T⁻¹)*y) := by
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    change (T⁻¹*x+(1-T⁻¹)*y,(1-T⁻¹) • z + T⁻¹ • w) ∈ A.body
    rw [add_comm _ (T⁻¹ • w)]
    exact v.convex (show (x,w) ∈ A.body from hw) (show (y,z) ∈ A.body from hz)
      h (sub_nonneg.mpr (inv_le_one_of_one_le₀ pt)) (add_sub_cancel _ _)
  have bd := measureReal_mono (μ := volume) sub (compact_section5 v.compact _).measure_lt_top.ne
  rw [measureReal_def,measure_vadd,Measure.addHaar_smul_of_nonneg volume h,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg h _),inv_pow] at bd
  exact (inv_mul_le_iff₀ (pow_pos p 5)).mp bd

theorem near_start (v : A.Valid W q C L) (wide : 2 ≤ W) (pt : 0 ≤ T)
    (hx : x ∈ Icc 0 T) :
    volume.real (section5 A.body x) ≤ (T+2)^5 * volume.real (section5 A.body 1) := by
  let y := (T+2-x)/(T+1)
  have hy : y ∈ Icc 0 W := by
    unfold y
    refine ⟨div_nonneg (by linarith [hx.2]) (by positivity),le_trans ?_ wide⟩
    rw [div_le_iff₀ (by positivity)]
    linarith [hx.1]
  have eq : (T+2)⁻¹*x+(1-(T+2)⁻¹)*y = 1 := by
    unfold y
    field_simp
    ring
  simpa only [eq] using mix v hy (show 1 ≤ T+2 by linarith) x

theorem near_end (v : A.Valid W q C L) (wide : 2 ≤ W) (pt : 0 ≤ T)
    (hx : x ∈ Icc (W-T) W) :
    volume.real (section5 A.body x) ≤ (T+2)^5 * volume.real (section5 A.body (W-1)) := by
  let y := (T+2-(W-x))/(T+1)
  have hy : W-y ∈ Icc 0 W := by
    have low : 0 ≤ y := div_nonneg (by linarith [hx.1]) (by positivity)
    have up : y ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith [hx.2])
    exact ⟨by linarith,by linarith⟩
  have eq : (T+2)⁻¹*x+(1-(T+2)⁻¹)*(W-y) = W-1 := by
    unfold y
    field_simp
    ring
  simpa only [eq] using mix v hy (show 1 ≤ T+2 by linarith) x

theorem at_one (v : A.Valid W q C L) (wide : 2 ≤ W) :
    volume.real (section5 A.body 1) ≤ C ∧ volume.real (section5 A.body (W-1)) ≤ C := by
  have bound (x : ℝ) (eq : depth W x = 1) : volume.real (section5 A.body x) ≤ C := by
    simpa only [eq,one_rpow,mul_one] using v.size x eq.ge
  exact ⟨bound _ (min_eq_left (by linarith)),bound _ (by
    simp only [depth,sub_sub_cancel]; exact min_eq_right (by linarith))⟩

theorem global_bound (v : A.Valid W q C L) (wide : 2 ≤ W) (pc : 0 ≤ C) (hq : q < 1)
    (right : ∀ z ∈ A.body, z.1 ≤ W) (px : 0 ≤ x) :
    volume.real (section5 A.body x) ≤ 3^5*C*(1+x) := by
  have hl := at_one v wide
  have base : (1+2)^5*C ≤ 3^5*C*(1+x) := by
    norm_num
    nlinarith
  by_cases left : x ≤ 1
  · exact (near_start v wide zero_le_one ⟨px,left⟩).trans
      ((mul_le_mul_of_nonneg_left hl.1 (by positivity)).trans base)
  by_cases endpt : x ≤ W
  · by_cases mid : W-1 ≤ x
    · exact (near_end v wide zero_le_one ⟨mid,endpt⟩).trans
        ((mul_le_mul_of_nonneg_left hl.2 (by positivity)).trans base)
    have far : 1 ≤ depth W x := le_min (le_of_not_ge left) (by linarith)
    refine (v.size x far).trans ((mul_le_mul_of_nonneg_left
      ((rpow_le_self_of_one_le far hq.le).trans (min_le_left x (W-x))) pc).trans ?_)
    nlinarith
  have empty : section5 A.body x = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun w hw => endpt (right (x,w) hw)
  rw [empty,measureReal_empty]
  positivity

end Matheron.Contact.Tangential.SlabChart
