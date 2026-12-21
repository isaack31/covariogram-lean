import GridDivisors
import ScaleMeans
import Laplace

/-! To get the required growth on the fixed side, only an upper
bound for the other factor on one family of escaping grids is needed. -/
open Set MeasureTheory Filter Matheron.Liu
open scoped Topology RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Matheron.Boundary
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {T : Set E}
    {f g : ℂ → ℂ} {s : ℕ → Scales} {b r : ℝ}

def logPair (f : ℂ → ℂ) (t : ℝ) :=
  Real.log ‖f t * f (-(t:ℂ))‖ / t

private theorem grid_ray_norm (ht : Body T) (u : E) (t : ℝ) :
    ‖ray T (axis u) (t:ℂ)‖ = (volume.real T)⁻¹ * laplace T (t • u) := by
  have eq : exponentialTransform T ((t:ℂ) • axis u) = (laplace T (t • u) : ℂ) := by
    unfold exponentialTransform laplace
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with x
    change Complex.exp ((t:ℂ) * (⟪u,x⟫:ℂ)) = _
    rw [real_inner_smul_left,Complex.ofReal_exp,Complex.ofReal_mul]
  rw [ray,eq,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (vol_pos ht).le,
    Complex.norm_real,Real.norm_of_nonneg (ht.laplace_pos _).le]

private theorem grid_ray_limit (ht : Body T) (u : E) :
    Tendsto (fun t : ℝ => Real.log ‖ray T (axis u) t‖ / t) atTop (𝓝 (ht.support 0 u)) := by
  have low := (tendsto_const_nhds (x := Real.log (volume.real T)⁻¹)).div_atTop
    (tendsto_id (α := ℝ) (x := atTop))
  have lim := low.add (ht.laplace_limit u)
  rw [zero_add] at lim
  refine lim.congr fun t => ?_
  rw [grid_ray_norm ht,Real.log_mul (inv_ne_zero (vol_pos ht).ne') (ht.laplace_pos _).ne',
    add_div]
  rfl

private theorem width_mean (ht : Body T) (u : E)
    (prod : ∀ z, f z * g z = ray T (axis u) z) :
    Tendsto (fun t => logPair f t + logPair g t) atTop
      (𝓝 (ht.support 0 u + ht.support 0 (-u))) := by
  have nz (v : E) (t : ℝ) : ray T (axis v) t ≠ 0 :=
    norm_ne_zero_iff.mp ((grid_ray_norm ht v t).trans_ne
      (mul_pos (inv_pos.mpr (vol_pos ht)) (ht.laplace_pos _)).ne')
  refine ((grid_ray_limit ht u).add (grid_ray_limit ht (-u))).congr fun t => ?_
  have eq : (f t * f (-(t:ℂ))) * (g t * g (-(t:ℂ))) =
      ray T (axis u) t * ray T (axis (-u)) t := by
    rw [mul_mul_mul_comm,prod,prod,map_neg,ray_reflect]
  have pos := mul_ne_zero (nz u t) (nz (-u) t)
  have both := eq.trans_ne pos
  unfold logPair
  rw [← add_div,← add_div,← Real.log_mul (norm_ne_zero_iff.mpr (left_ne_zero_of_mul both))
    (norm_ne_zero_iff.mpr (right_ne_zero_of_mul both)),← norm_mul,eq,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (nz u t)) (norm_ne_zero_iff.mpr (nz (-u) t))]

theorem growth_of_mean_gap {w : ℝ} (escape : Scales.Escapes s)
    (limit : Tendsto (fun t => logPair f t + logPair g t) atTop (𝓝 w))
    (bound : ∀ᶠ n in atTop, (s n).avg (logPair g) ≤ b) (gap : b < w) :
    OppositeGrowth f := by
  let δ := (w-b)/2
  have pd : 0 < δ := half_pos (sub_pos.mpr gap)
  refine ⟨δ,pd,?_⟩
  intro small
  have ev : ∀ᶠ t : ℝ in atTop, logPair f t ≤ δ := by
    filter_upwards [small,eventually_gt_atTop (0:ℝ)] with t st pt
    unfold logPair
    rw [div_le_iff₀ pt]
    by_cases zero : f t * f (-(t:ℂ)) = 0
    · rw [zero,norm_zero,Real.log_zero]
      exact (mul_pos pd pt).le
    exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr zero)).mpr (not_le.mp st).le
  obtain ⟨R,late⟩ := eventually_atTop.mp ev
  have high := (escape.limit limit).eventually
    (lt_mem_nhds (show δ+b < w by unfold δ; linarith))
  obtain ⟨n,lo,hi,top⟩ := ((escape R).and (bound.and high)).exists
  have up : (s n).avg (logPair f) ≤ δ := by
    rw [← (s n).const δ]
    exact (s n).mono fun i hi => late _ (lo i hi)
  rw [Scales.add] at top
  exact top.not_ge (add_le_add up hi)

theorem GridDivisor.of_product (ht : Body T) (u : E) (hf : Ray f)
    (real : ∀ z, f (conj z) = conj (f z))
    (prod : ∀ z, f z * g z = Liu.ray T (axis u) (z/r))
    (escape : Scales.Escapes s) (bound : ∀ᶠ n in atTop, (s n).avg (logPair g) ≤ b)
    (gap : b < ht.support 0 (r⁻¹ • u) + ht.support 0 (-(r⁻¹ • u))) :
    GridDivisor (Liu.ray T (axis u)) f r := by
  have eq (z : ℂ) : f z * g z = Liu.ray T (axis (r⁻¹ • u)) z := by
    have scale : (z/(r:ℂ)) • axis u = z • axis (r⁻¹ • u) := by
      rw [map_smul]
      ext1 x
      change z/(r:ℂ) * axis u x = z * (r⁻¹ • axis u x)
      rw [← Complex.coe_smul,smul_eq_mul,Complex.ofReal_inv,div_eq_mul_inv,mul_assoc]
    rw [prod,Liu.ray,Liu.ray,scale]
  refine ⟨hf,real,growth_of_mean_gap escape (width_mean ht _ eq) bound gap,?_⟩
  intro z hz
  rw [← prod,hz,zero_mul]

end Matheron.Boundary
