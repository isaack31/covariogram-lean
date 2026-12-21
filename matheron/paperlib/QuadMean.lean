import SingleContact

/-! Quadratic lower bound at every real tilt. Only one fibre with
interior is needed. The exposed fibre itself can be a singleton. -/
open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {J : Set (X × Y)} {u : X}

/-- Use the reference area divided by the tilt as the gain factor.
The contracted fibre contains a copy scaled by the reciprocal tilt. -/
theorem quadratic_contact (base : Body (Prod.fst '' J)) (k : IsCompact J)
    (v : Convex ℝ J) (dim : Module.finrank ℝ Y = 2)
    {y : X} (hy : y ∈ Prod.fst '' J) (full : (interior (sliceAt J y)).Nonempty) (u : X) :
    ∃ c > (0:ℝ), ∀ t : ℝ, 2 ≤ t → c ≤ t^2 * areaMean J u t := by
  let D := Prod.fst '' J
  let f (z : X) := volume.real (sliceAt J z)
  have i : IntegrableOn f D := by
    have hi := excessMass_integrable k (∅ : Set Y)
    unfold excessMass at hi
    simpa [f,D] using hi
  have a : 0 < f y := ENNReal.toReal_pos ((isOpen_interior.measure_pos volume full).trans_le
    (measure_mono interior_subset)).ne' (sliceAt_compact k y).measure_lt_top.ne
  let p := Real.exp (⟪u,y⟫ - base.support 0 u) / 4
  have pp : 0 < p := div_pos (Real.exp_pos _) (by norm_num)
  refine ⟨p*f y,mul_pos pp a,fun t ht => ?_⟩
  have pt : 0 < t := by linarith
  have gain (x : X) (hx : x ∈ D) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
      r^2 * f y ≤ f ((1-r) • x+r • y) := by
    obtain ⟨⟨x,z⟩,hz,rfl⟩ := hx
    have inc : shifted (r • sliceAt J y) (-((1-r) • z)) ⊆
        sliceAt J ((1-r) • x+r • y) := by
      rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
      change ((1-r) • x+r • y,r • w - -((1-r) • z)) ∈ J
      rw [sub_neg_eq_add,add_comm (r • w)]
      exact v hz (show (y,w) ∈ J from hw) (sub_nonneg.mpr hr') hr (sub_add_cancel _ _)
    have m := measureReal_mono (μ := volume) inc (sliceAt_compact k _).measure_lt_top.ne
    rw [shifted_volume,measureReal_def,Measure.addHaar_smul_of_nonneg volume hr,dim,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr _)] at m
    exact m
  have j : IntegrableOn (fun _ : X => (1:ℝ)) D := integrableOn_const base.compact.measure_lt_top.ne
  have one : tiltedMean D u (fun _ => 1) t = 1 := by
    simp only [tiltedMean,mul_one]
    exact div_self (base.laplace_pos _).ne'
  have step := tilted_transfer base u i (fun _ _ => measureReal_nonneg)
    hy (div_pos a pt) zero_lt_one 0 (fun x hx => by simpa using hx) j
    (fun _ _ => zero_le_one) ht (fun x hx => by
      rw [one_smul,add_zero,mul_one,show f y / t * t⁻¹ = (t⁻¹)^2*f y by ring]
      exact gain _ hx _ (inv_pos.mpr pt).le (inv_le_one_of_one_le₀ (by linarith)))
  rw [one,one_pow,mul_one,mul_one] at step
  change p * f y ≤ t^2 * tiltedMean D u f t
  calc
    _ = t * (Real.exp (⟪u,y⟫ - base.support 0 u) * (f y / t) / 4) := by
      unfold p
      field_simp
    _ ≤ _ := by rw [sq,mul_assoc]; exact mul_le_mul_of_nonneg_left step pt.le

end Matheron.Boundary
