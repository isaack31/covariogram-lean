import SupportPlane

/-! The right derivative of the support profile selects a point of the
exposed face, even when the horizontal width is zero. -/
open Set MeasureTheory Filter
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Profile
local notation "P" => ℝ × ℝ
variable {K L : Set P} {R S : ℝ}

theorem Width.convex_supAt (k : Width K R) : ConvexOn ℝ univ (supAt K) := by
  refine ⟨convex_univ,?_⟩
  intro u _ v _ a b ha hb hab
  simp only [smul_eq_mul]
  obtain ⟨z,hz,eq⟩ := k.attains (a*u+b*v)
  rw [← eq]
  calc
    _ = a * (u*z.1+z.2) + b * (v*z.1+z.2) := by linear_combination -z.2 * hab
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (k.le_sup u hz) ha)
      (mul_le_mul_of_nonneg_left (k.le_sup v hz) hb)

theorem Width.cont_supAt (k : Width K R) : Continuous (supAt K) := by
  simpa using k.convex_supAt.continuousOn_interior

theorem Width.right_deriv (k : Width K R) (t : ℝ) :
    HasDerivWithinAt (supAt K) (absc K t) (Ioi t) t := by
  rw [absc,← derivWithin_Ioi_eq_Ici]
  exact k.convex_supAt.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)

theorem Width.mono (k : Width K R) : Monotone (absc K) := by
  intro x y le
  simp only [absc,← derivWithin_Ioi_eq_Ici]
  exact k.convex_supAt.monotoneOn_rightDeriv (by simp) (by simp) le

theorem Width.primitive (k : Width K R) {a b : ℝ} (le : a ≤ b) :
    (∫ t in Icc a b, absc K t) = supAt K b - supAt K a := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le le]
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := supAt K)
    k.cont_supAt.continuousOn (fun t _ => k.right_deriv t) k.mono.intervalIntegrable

theorem Width.absc_add (k : Width K R) (l : Width L S) (t : ℝ) :
    absc (K+L) t = absc K t + absc L t := by
  have eq : supAt (K+L) = supAt K + supAt L := funext (k.sup_add l)
  rw [absc,← derivWithin_Ioi_eq_Ici,eq]
  exact ((k.right_deriv t).add (l.right_deriv t)).derivWithin (uniqueDiffWithinAt_Ioi t)

/-- Every maximizer at t lies to the left of the selected one. -/
theorem Width.maximizer_le (k : Width K R) {t : ℝ} {z : P} (hz : z ∈ K)
    (eq : t*z.1+z.2 = supAt K t) : z.1 ≤ absc K t := by
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope'
    (by simp : t ∉ Ioi t)).mp (k.right_deriv t))
  filter_upwards [self_mem_nhdsWithin] with u hu
  change t < u at hu
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hu)]
  linarith only [eq,k.le_sup u hz]

/-- For u > t all maximizing points at u have abscissa at least the
right derivative at t. Project the closed set of such contacts. -/
theorem Width.contact (k : Width K R) (t : ℝ) :
    (absc K t, supAt K t - t * absc K t) ∈ K := by
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp k.compact
  let G := {p : ℝ × ↥K | p.1*(p.2 : P).1+(p.2 : P).2 = supAt K p.1} ∩
    {p : ℝ × ↥K | absc K t ≤ (p.2 : P).1}
  have closed : IsClosed G := by
    refine IsClosed.inter ?_ ?_
    · exact isClosed_eq (by fun_prop) (k.cont_supAt.comp continuous_fst)
    exact isClosed_le continuous_const (by fun_prop)
  have hit : t ∈ Prod.fst '' G := by
    have inc : Ioi t ⊆ Prod.fst '' G := by
      intro u hu
      change t < u at hu
      obtain ⟨z,hz,eq⟩ := k.attains u
      refine ⟨(u,⟨z,hz⟩),⟨eq,?_⟩,rfl⟩
      change absc K t ≤ z.1
      have bd := k.convex_supAt.le_slope_of_hasDerivWithinAt_Ioi
        (mem_univ t) (mem_univ u) hu (k.right_deriv t)
      rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hu)] at bd
      apply (mul_le_mul_iff_left₀ (sub_pos.mpr hu)).mp
      linarith only [bd,eq,k.le_sup t hz]
    apply closure_minimal inc (isClosedMap_fst_of_compactSpace _ closed)
    rw [closure_Ioi]
    exact le_refl t
  obtain ⟨⟨u,z⟩,⟨eq,lo⟩,hu⟩ := hit
  change u = t at hu
  subst u
  change t*(z : P).1+(z : P).2 = supAt K t at eq
  change absc K t ≤ (z : P).1 at lo
  have first := le_antisymm lo (k.maximizer_le z.property eq)
  have second : supAt K t - t * absc K t = (z : P).2 := by
    rw [first]
    linarith only [eq]
  rw [second,first]
  exact z.property

theorem Width.bound (k : Width K R) (t : ℝ) : |absc K t| ≤ R := by
  rw [abs_le]
  change absc K t ∈ Icc (-R) R
  rw [← k.image]
  exact ⟨_,k.contact t,rfl⟩

theorem Width.tangent (k : Width K R) (t u : ℝ) :
    supAt K t + (u-t) * absc K t ≤ supAt K u := by
  have h := k.le_sup u (k.contact t)
  change u * absc K t + (supAt K t - t * absc K t) ≤ supAt K u at h
  linarith only [h]

end Matheron.Profile
