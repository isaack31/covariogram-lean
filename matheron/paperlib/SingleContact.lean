import PlanarBlend
import TiltExcess

/-! One supporting section with two points suffices. No convergence of
the shapes or diameters of the neighbouring sections is assumed. -/
open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {J : Set (X × Y)} {T : Set Y} {u : X} {s d : Y} {w : Y →L[ℝ] ℂ}

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem slice_convex (v : Convex ℝ J) (y : X) : Convex ℝ (sliceAt J y) := by
  intro p hp q hq r t hr ht e
  have h := v (show (y,p) ∈ J from hp) (show (y,q) ∈ J from hq) hr ht e
  change (r • y+t • y,r • p+t • q) ∈ J at h
  rw [← add_smul,e,one_smul] at h
  exact h

def areaMean (J : Set (X × Y)) (u : X) :=
  tiltedMean (Prod.fst '' J) u (fun x => volume.real (sliceAt J x))

/-- The first contraction is toward a full fibre. The second keeps
half the width of one supporting section, at no cost in tilt. -/
theorem single_contact (base : Body (Prod.fst '' J)) (k : IsCompact J) (v : Convex ℝ J)
    (dim : Module.finrank ℝ Y = 2)
    {a : X} (ha : a ∈ Prod.fst '' J) (top : ∀ x ∈ Prod.fst '' J, ⟪u,x⟫ ≤ ⟪u,a⟫)
    (two : (sliceAt J a).Nontrivial)
    {y : X} (hy : y ∈ Prod.fst '' J) (full : (interior (sliceAt J y)).Nonempty) :
    ∃ c > (0:ℝ), ∀ t : ℝ, 2 ≤ t → c ≤ t * areaMean J u t := by
  let T := sliceAt J a
  let U := sliceAt J y
  have kt : IsCompact T := sliceAt_compact k a
  have ku : IsCompact U := sliceAt_compact k y
  have vu : Convex ℝ U := slice_convex v y
  obtain ⟨p,hp,b,hb,ab⟩ := two
  have gap := sub_pos.mpr (sum_gain ku vu full kt hp hb ab)
  let ε := (volume.real (T+U)-volume.real U)/4
  have he : 0 < ε := div_pos gap (by norm_num)
  let r : ℝ := 1/2
  have hr : 0 < r := by norm_num [r]
  have move (x) (hx : x ∈ Prod.fst '' J) :
      r • x+r • a ∈ Prod.fst '' J ∧ ⟪u,x⟫ ≤ ⟪u,r • x+r • a⟫ := by
    refine ⟨base.convex hx ha hr.le hr.le (by norm_num [r]),?_⟩
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    unfold r
    linarith only [top x hx]
  have i : IntegrableOn (fun x => volume.real (sliceAt J x)) (Prod.fst '' J) := by
    have hi := excessMass_integrable k (∅ : Set Y)
    unfold excessMass at hi
    simpa using hi
  refine ⟨_,div_pos (mul_pos (mul_pos (Real.exp_pos _) he) (sq_pos_of_pos hr)) (by norm_num),
    tilted_lower_after base u i (fun _ _ => measureReal_nonneg) hy he hr (r • a) move ?_⟩
  intro x hx t ht ht'
  obtain ⟨z,hz⟩ : ∃ z : Y, (x,z) ∈ J := by
    obtain ⟨⟨x,z⟩,hz,rfl⟩ := hx
    exact ⟨z,hz⟩
  have inc : shifted (r • (T+t • U)) (-(r • ((1-t) • z))) ⊆
      sliceAt J (r • ((1-t) • x+t • y)+r • a) := by
    rintro _ ⟨_,⟨_,⟨w,hw,_,⟨q,hq,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    have mix := v hz (show (y,q) ∈ J from hq) (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)
    have h := v mix (show (a,w) ∈ J from hw) hr.le hr.le (by norm_num [r])
    change (r • ((1-t) • x+t • y)+r • a,r • (w+t • q) - -(r • ((1-t) • z))) ∈ J
    rw [show r • (w+t • q) - -(r • ((1-t) • z)) = r • ((1-t) • z+t • q)+r • w by
      simp only [smul_add]; abel]
    exact h
  have bd := measureReal_mono (μ := volume) inc (sliceAt_compact k _).measure_lt_top.ne
  rw [shifted_volume] at bd
  have sc : volume.real (r • (T+t • U)) = r^2 * volume.real (T+t • U) := by
    rw [measureReal_def,Measure.addHaar_smul_of_nonneg volume hr.le,dim,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    rfl
  rw [sc,Mean.plane_blend_area dim ku vu (full.mono interior_subset) kt (slice_convex v a) ⟨p,hp⟩ ht] at bd
  refine le_trans ?_ bd
  unfold ε r
  linarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ volume.real U from measureReal_nonneg),
    mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ volume.real T from measureReal_nonneg)]

end Matheron.Boundary
