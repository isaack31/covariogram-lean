import GainAverage
import FibreCaps
import TwoSigns

/-! A point at the first contact is incompatible with a quadratic
trace at both signs of the second tilt and the reversed polynomial
representation of the actual area averages. -/
open Set MeasureTheory Filter Polynomial
open scoped RealInnerProductSpace Pointwise Topology
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {I J : Set (X₂ × Y)} {y : X₂} {v u : X₂}

/-- The averaged area of the sum is the first mean plus the excess. -/
def jointArea (I J : Set (X₂ × Y)) (u v : X₂) (s t : ℝ) :=
  areaMean I u s + meanGain I J u v s t

private theorem upper_order (k : IsCompact I) (l : IsCompact J)
    (ci : Convex ℝ I) (cj : Convex ℝ J) (dim : Module.finrank ℝ Y = 2)
    (bi : Body (Prod.fst '' I)) (bj : Body (Prod.fst '' J))
    (hy : y ∈ Prod.fst '' J) (fy : (interior (sliceAt J y)).Nonempty)
    {C₀ : ℝ} (rate : ∀ᶠ t : ℝ in atTop, t^2 * areaMean J v t ≤ C₀)
    (u : X₂) :
    ∃ B, ∀ᶠ t : ℝ in atTop, ∀ s, t * (jointArea I J u v s t - areaMean I u s) ∈ Icc 0 B := by
  obtain ⟨η,p,e,inside⟩ := uniform_copy k fy
  let c := Real.exp (⟪v,y⟫ - bj.support 0 v) * (η/2) / 4
  have pc : 0 < c := by unfold c; positivity
  refine ⟨C₀/c,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),rate] with t ht h s
  rw [jointArea,add_sub_cancel_left]
  have pt : 0 ≤ t := by linarith
  refine ⟨mul_nonneg pt (mean_nonneg k l bi bj u v s t),(le_div_iff₀ pc).mpr ?_⟩
  have up : c * meanGain I J u v s t ≤ t * areaMean J v t :=
    mean_upper k l ci cj dim bi bj hy p e inside u v s ht
  linarith only [mul_le_mul_of_nonneg_left up pt,h]

/-- At x = 1/s the two rows have already absorbed the fixed
denominators. The point hypothesis concerns only the first base. -/
theorem no_point_rows (k : IsCompact I) (l : IsCompact J)
    (ci : Convex ℝ I) (cj : Convex ℝ J) (dim : Module.finrank ℝ Y = 2)
    (bi : Body (Prod.fst '' I)) (bj : Body (Prod.fst '' J))
    {x₀ : X₂} (hx₀ : x₀ ∈ Prod.fst '' I) (full : (interior (sliceAt I x₀)).Nonempty)
    (hy : y ∈ Prod.fst '' J) (fy : (interior (sliceAt J y)).Nonempty)
    {p : Y} (point : ∀ x ∈ Prod.fst '' I, ⟪u,x⟫ = bi.support 0 u → sliceAt I x ⊆ {p})
    {Cpos Cneg : ℝ}
    (plus : ∀ᶠ t : ℝ in atTop, t^2 * areaMean J v t ≤ Cpos)
    (minus : ∀ᶠ t : ℝ in atTop, t^2 * areaMean J (-v) t ≤ Cneg)
    (R S : ℝ → ℝ[X]) (V : ℝ[X]) {d : ℕ}
    (deg : ∀ t, (S t).natDegree ≤ d) (degV : V.natDegree ≤ d)
    (pos : ∀ x : ℝ, 0 < x → 0 < (R x).eval 0) (pv : 0 < V.eval 0)
    (row : ∀ x : ℝ, 0 < x → ∀ t : ℝ, t ≠ 0 →
      jointArea I J u v x⁻¹ t = (R x).eval t⁻¹ * (S t).eval x)
    (col : ∀ x : ℝ, 0 < x → areaMean I u x⁻¹ = (R x).eval 0 * V.eval x) : False := by
  refine no_two_sign_gain R S V deg degV pos pv (fun x => jointArea I J u v x⁻¹)
    (fun x => areaMean I u x⁻¹) ?_ col ?_ ?_
  · intro x px
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht s hs
    rcases hs with e | e
    · simpa only [show s = 1 from e,one_mul] using row x px t ht.ne'
    simpa only [show s = -1 from e,neg_one_mul,inv_neg] using row x px (-t) (neg_ne_zero.mpr ht.ne')
  · intro x _
    obtain ⟨B,hB⟩ := upper_order k l ci cj dim bi bj hy fy plus u
    obtain ⟨D,hD⟩ := upper_order k l ci cj dim bi bj hy fy minus u
    refine ⟨max B D,?_⟩
    filter_upwards [hB,hD] with t b e
    have flip : jointArea I J u v x⁻¹ (-t) = jointArea I J u (-v) x⁻¹ t := by
      simp only [jointArea,meanGain,innerGain,tiltedMean,neg_smul,smul_neg]
    rw [flip]
    exact ⟨⟨(b _).1,(b _).2.trans (le_max_left _ _)⟩,
      ⟨(e _).1,(e _).2.trans (le_max_right _ _)⟩⟩
  intro M pM
  have low := mean_relative k l ci cj dim bi bj hx₀ full hy
    (fun _ h => large_copy_on_cap k bi point fy h) v pM
  filter_upwards [(tendsto_inv_nhdsGT_zero.eventually low)] with x hx
  filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
  dsimp only [jointArea]
  linarith only [hx t ht,mul_nonneg (by linarith : 0 ≤ t) (mean_nonneg k l bi bj u v x⁻¹ (-t))]

theorem jointArea_limit (k : IsCompact I) (l : IsCompact J)
    (ci : Convex ℝ I) (cj : Convex ℝ J) (dim : Module.finrank ℝ Y = 2)
    (bi : Body (Prod.fst '' I)) (bj : Body (Prod.fst '' J))
    (hy : y ∈ Prod.fst '' J) (fy : (interior (sliceAt J y)).Nonempty)
    {C₀ : ℝ} (rate : ∀ᶠ t : ℝ in atTop, t^2 * areaMean J v t ≤ C₀)
    (u : X₂) (s : ℝ) :
    Tendsto (jointArea I J u v s) atTop (𝓝 (areaMean I u s)) := by
  obtain ⟨B,hB⟩ := upper_order k l ci cj dim bi bj hy fy rate u
  have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const B
  rw [zero_mul] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hB,eventually_gt_atTop (0:ℝ)] with t b pt
  rw [Real.norm_eq_abs,abs_of_nonneg (nonneg_of_mul_nonneg_right (b s).1 pt)]
  exact (le_inv_mul_iff₀ pt).mpr (b s).2

theorem areaMean_pos (k : IsCompact I) (ci : Convex ℝ I) (dim : Module.finrank ℝ Y = 2)
    (bi : Body (Prod.fst '' I)) {x : X₂} (hx : x ∈ Prod.fst '' I)
    (full : (interior (sliceAt I x)).Nonempty) (u : X₂) (s : ℝ) :
    0 < areaMean I u s := by
  obtain ⟨c,pc,low⟩ := quadratic_contact bi k ci dim hx full ((s/2) • u)
  have h := low 2 le_rfl
  unfold areaMean tiltedMean at h ⊢
  rw [smul_smul,show 2 * (s / 2) = s by ring] at h
  linarith

end Matheron.Boundary
