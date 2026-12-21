import FaceTilt
import ScaleGap

/-! Compare two genuine thickenings of the same family of sections.
Only the existence of an inscribed translate is used. There is no
measurability requirement on the translating vectors. -/
open Set Module MeasureTheory Filter
open scoped Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)

private theorem tilted_gap {D : Set Plane} (hD : Body D) {f g h : Plane → ℝ}
    (i : IntegrableOn f D) (j : IntegrableOn g D) (k : IntegrableOn h D)
    {δ a b : ℝ} (u : Plane) (s : ℝ)
    (gap : ∀ y ∈ D, δ * f y ≤ a^2 * g y - b^2 * h y) :
    δ * tiltedMean D u f s ≤ a^2 * tiltedMean D u g s - b^2 * tiltedMean D u h s := by
  let w (y : Plane) := Real.exp ⟪s • u,y⟫
  have cw : Continuous w := Real.continuous_exp.comp (innerSL ℝ (s • u)).continuous
  have iw {r : Plane → ℝ} (hr : IntegrableOn r D) (t : ℝ) :
      IntegrableOn (fun y => t * (w y * r y)) D := by
    have m : IntegrableOn (fun y => w y * r y) D := hr.continuousOn_mul cw.continuousOn hD.compact
    exact m.const_mul t
  unfold tiltedMean
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← sub_div]
  refine div_le_div_of_nonneg_right ?_ (hD.laplace_pos (s • u)).le
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub (iw j (a^2)) (iw k (b^2))]
  apply setIntegral_mono_on (iw i δ) ((iw j (a^2)).sub (iw k (b^2))) hD.compact.measurableSet
  intro y hy
  change δ * (w y * f y) ≤ a^2 * (w y * g y) - b^2 * (w y * h y)
  rw [mul_left_comm δ,mul_left_comm (a^2),mul_left_comm (b^2),← mul_sub]
  exact mul_le_mul_of_nonneg_left (gap y hy) (Real.exp_pos _).le

abbrev commonPlane (P Q : Set E₆) := (directions P ⊓ directions Q : Submodule ℝ E₆)

variable {K P Q : Set E₆} {p : E₆ →ₗ[ℝ] Plane}
variable {T : Set ↥(commonPlane P Q)}

/-- At k = 1/(1+λ), this is k² times the tilted area of U + λT. -/
def scaleMean (P : Set E₆) (p : E₆ →ₗ[ℝ] Plane) {V : Submodule ℝ E₆}
    (T : Set V) (u : Plane) (k s : ℝ) : ℝ :=
  k^2 * tiltedMean (p '' P) u (baseArea P p (((1-k)/k) • T)) s

open Polynomial in
/-- The two-scale criterion on the projected sections themselves. -/
theorem split_of_nested_scales (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (d : finrank ℝ (commonPlane P Q) = 2)
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    (hc : 0 < volume.real T)
    (inside : ∀ x ∈ P, ∃ z : commonPlane P Q, {z} + T ⊆ sectionAt P (commonPlane P Q) x)
    (ker : LinearMap.ker p = directions Q) (u : Plane)
    {a b : ℝ} (hb : 0 < b) (ab : b < a) (ha : a ≤ 1)
    (rat : ∃ U V : ℝ[X], (∀ t, V.eval t ≠ 0) ∧ ∀ t,
      U.eval t / V.eval t = scaleMean P p T u a t / scaleMean P p T u b t)
    (la : Tendsto (scaleMean P p T u a) atTop (𝓝 (volume.real T)))
    (lb : Tendsto (scaleMean P p T u b) atTop (𝓝 (volume.real T))) :
    Splits (K-K) := by
  let Z : Set ↥(commonPlane P Q) := {0}
  have plain (x : E₆) : area P Z x = volume.real (sectionAt P (commonPlane P Q) x) := by
    simp [area,Z]
  have lo (x : E₆) (hx : x ∈ P) : volume.real T ≤ area P Z x := by
    obtain ⟨z,hz⟩ := inside x hx
    have le := measureReal_mono (μ := volume) hz (section_compact k (commonPlane P Q) x).measure_lt_top.ne
    rw [show {z} + T = z +ᵥ T by rw [singleton_add]; rfl,measureReal_def,measure_vadd] at le
    rw [plain]
    exact le
  have base := projected_body hK sum k v dq ker
  have hi := excess_integrable (T := Z) k isCompact_singleton ker (volume.real T)
  rcases split_or_tilt hK sum k v dq d (T := Z) isCompact_singleton (convex_singleton _)
    (singleton_nonempty _) hc lo base hi (fun x hx => by rw [baseArea_eq ker x hx]) u with
    split | ⟨r,hr,bound⟩
  · exact split
  obtain ⟨U,V,nz,id⟩ := rat
  have it (s : ℝ) : IntegrableOn (baseArea P p (s • T)) (p '' P) := by
    simpa only [sub_zero] using excess_integrable k (kt.smul s) ker 0
  have gap (s : ℝ) :
      (a-b)^2 * tiltedMean (p '' P) u (fun y => baseArea P p Z y - volume.real T) s ≤
        scaleMean P p T u a s - scaleMean P p T u b s := by
    refine tilted_gap base hi (it ((1-a)/a)) (it ((1-b)/b)) (a := a) (b := b) u s ?_
    rintro _ ⟨x,hx,rfl⟩
    rw [baseArea_eq ker x hx,plain,baseArea_eq ker x hx,baseArea_eq ker x hx]
    exact Mean.plane_scale_gap d (section_compact k (commonPlane P Q) x) (section_convex v (commonPlane P Q) x)
      ⟨0,by simpa [sectionAt] using hx⟩ kt vt nt (inside x hx) hb ab ha
  have ord (t : ℝ) : 1 ≤ scaleMean P p T u a t / scaleMean P p T u b t := by
    have pb : 0 < scaleMean P p T u b t := by
      apply hc.trans_le
      rw [scaleMean,mul_comm]
      apply (div_le_iff₀ (sq_pos_of_pos hb)).mp
      refine tilted_mono_const base u (it ((1-b)/b)) ?_ t
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨z,hz⟩ := inside x hx
      rw [baseArea_eq ker x hx,div_le_iff₀ (sq_pos_of_pos hb),mul_comm]
      exact Mean.scale_lower d (section_compact k _ x) kt vt hz hb (ab.le.trans ha)
    apply (one_le_div pb).mpr
    apply sub_nonneg.mp
    refine le_trans (mul_nonneg (sq_nonneg _) (tilted_mono_const base u hi ?_ t)) (gap t)
    rintro _ ⟨x,hx,rfl⟩
    rw [baseArea_eq ker x hx]
    exact sub_nonneg.mpr (lo x hx)
  have flat := Edge.ordered_gap nz id ord hc la lb
  have pos := mul_pos (sq_pos_of_pos (sub_pos.mpr ab)) hr
  exfalso
  apply pos.not_ge
  refine ge_of_tendsto flat ?_
  filter_upwards [bound,eventually_ge_atTop (0:ℝ)] with s h hs
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg (a-b))).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hs
  exact gap s

end Matheron.Boundary
