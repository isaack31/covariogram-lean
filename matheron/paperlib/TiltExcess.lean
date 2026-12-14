import SplitExcess
import TwoScales

/-! A contraction on a planar base gives a uniform lower bound for
the exponentially tilted mean of an excess on the contracted copy. -/
open Set Module MeasureTheory Filter
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)

def tiltedMean (D : Set Plane) (u : Plane) (f : Plane → ℝ) (s : ℝ) : ℝ :=
  (∫ x in D, Real.exp ⟪s • u,x⟫ * f x) / laplace D (s • u)

theorem tilted_lower {D : Set Plane} (hD : Body D) (u : Plane) {f : Plane → ℝ}
    (hi : IntegrableOn f D) (pos : ∀ x ∈ D, 0 ≤ f x)
    {y : Plane} (hy : y ∈ D) {ε : ℝ} (he : 0 < ε)
    (gain : ∀ x ∈ D, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ε*t ≤ f ((1-t) • x+t • y)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in atTop, c ≤ s * tiltedMean D u f s := by
  let C := Real.exp (⟪u,y⟫ - hD.support 0 u) * ε
  have cp : 0 < C := mul_pos (Real.exp_pos _) he
  refine ⟨C/4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with s hs
  have sp : 0 < s := by linarith
  let a := 1 - s⁻¹
  let b := s⁻¹ • y
  let w (x : Plane) := Real.exp ⟪s • u,x⟫
  let W (x : Plane) := w x * f x
  let g := D.indicator W
  have half : 1/2 ≤ a := by
    have := (inv_le_inv₀ sp (by norm_num : (0:ℝ) < 2)).mpr hs
    unfold a
    linarith
  have ap : 0 < a := by linarith
  have ip := inv_pos.mpr sp
  have cm : Continuous w := Real.continuous_exp.comp (innerSL ℝ (s • u)).continuous
  have meas := hD.compact.measurableSet
  have ig : Integrable g :=
    (integrable_indicator_iff meas).mpr (hi.continuousOn_mul cm.continuousOn hD.compact)
  have ipt : Integrable (fun x => g (a • x + b)) := (ig.comp_add_right b).comp_smul ap.ne'
  have iw : Integrable (D.indicator w) :=
    (integrable_indicator_iff meas).mpr (cm.continuousOn.integrableOn_compact hD.compact)
  have step : C * laplace D (s • u) ≤ s * ((a^2)⁻¹ * ∫ x in D, W x) := by
    calc
      _ = ∫ x, C * D.indicator w x := by rw [integral_const_mul,integral_indicator meas]; rfl
      _ ≤ ∫ x, s * g (a • x + b) := by
        apply integral_mono (iw.const_mul C) (ipt.const_mul s)
        intro x
        change C * D.indicator w x ≤ s * g (a • x + b)
        by_cases hx : x ∈ D
        · have mem := hD.convex hx hy ap.le ip.le (sub_add_cancel _ _)
          have small := gain x hx s⁻¹ ip.le (by unfold a at half; linarith)
          have sup := hD.le_support 0 u hx
          rw [sub_zero] at sup
          have cmp : Real.exp (⟪u,y⟫ - hD.support 0 u) * w x ≤ w (a • x + b) := by
            unfold w a b
            rw [← Real.exp_add,Real.exp_le_exp,inner_add_right,real_inner_smul_right,
              real_inner_smul_right,real_inner_smul_left,real_inner_smul_left]
            have ident : (1-s⁻¹)*(s*⟪u,x⟫) + s⁻¹*(s*⟪u,y⟫) =
                s*⟪u,x⟫ - ⟪u,x⟫ + ⟪u,y⟫ := by field_simp
            rw [ident]
            change ⟪u,x⟫ ≤ hD.support 0 u at sup
            linarith
          change a • x + b ∈ D at mem
          rw [indicator_of_mem hx]
          unfold g
          rw [indicator_of_mem mem]
          unfold W C
          calc
            _ = s * ((Real.exp (⟪u,y⟫ - hD.support 0 u) * w x) * (ε*s⁻¹)) := by
              field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul cmp small
              (mul_nonneg he.le ip.le) (Real.exp_pos _).le) sp.le
        · rw [indicator_of_notMem hx,mul_zero]
          exact mul_nonneg sp.le (indicator_nonneg
            (fun z hz => mul_nonneg (Real.exp_pos _).le (pos z hz)) _)
      _ = _ := by
        rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
          (fun x => g (x+b)) a (hR := ap.le),integral_add_right_eq_self,
          finrank_euclideanSpace_fin,smul_eq_mul]
        unfold g
        rw [integral_indicator meas]
  unfold tiltedMean
  rw [← mul_div_assoc,le_div_iff₀ (hD.laplace_pos _)]
  have l := mul_le_mul_of_nonneg_right step (sq_nonneg a)
  have eq : s * ((a^2)⁻¹ * ∫ x in D, W x) * a^2 = s * ∫ x in D, W x := by field_simp
  rw [eq] at l
  refine le_trans ?_ l
  have aa : 1 / 4 ≤ a ^ 2 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left aa (mul_pos cp (hD.laplace_pos (s • u))).le]


variable {K P Q : Set E₆} {p : E₆ →ₗ[ℝ] Plane}
  {T : Set ↥(directions P ⊓ directions Q : Submodule ℝ E₆)} {c : ℝ}

/-- The integrable function f on the projected base is the actual
excess of the thickened section over the lower bound. -/
theorem split_or_tilt (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (d : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 2)
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    (hc : 0 < c) (lo : ∀ x ∈ P, c ≤ area P T x)
    (base : Body (p '' P)) {f : Plane → ℝ} (hi : IntegrableOn f (p '' P))
    (hf : ∀ x ∈ P, f (p x) = area P T x - c) (u : Plane) :
    Splits (K-K) ∨ ∃ b : ℝ, 0 < b ∧ ∀ᶠ s in atTop, b ≤ s * tiltedMean (p '' P) u f s := by
  rcases split_or_linear_excess hK sum k v dq d kt vt nt hc lo with split | ⟨y,hy,ε,he,gain⟩
  · exact Or.inl split
  right
  refine tilted_lower base u hi ?_ (mem_image_of_mem p hy) he ?_
  · rintro _ ⟨x,hx,rfl⟩
    rw [hf _ hx]
    exact sub_nonneg.mpr (lo _ hx)
  · rintro _ ⟨x,hx,rfl⟩ t ht ht'
    rw [← map_smul,← map_smul,← map_add,hf _ (v hx hy (sub_nonneg.mpr ht') ht
      (sub_add_cancel _ _))]
    linarith only [gain x hx t ht ht']

open Polynomial in
/-- The two-scale branch of Theorem 39, provided the contact identities
have given the even rational quotient and the mixed area formula. -/
theorem split_of_two_scales (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (d : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 2)
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    (hc : 0 < c) (lo : ∀ x ∈ P, c ≤ area P T x)
    (base : Body (p '' P)) {f : Plane → ℝ} (hi : IntegrableOn f (p '' P))
    (hf : ∀ x ∈ P, f (p x) = area P T x - c) (u : Plane)
    {A B e : ℝ → ℝ} {a b : ℝ} (hb : 0 < b) (ab : b < a) (ha : a ≤ 1)
    (rat : ∃ U V : ℝ[X], (∀ t, V.eval t ≠ 0) ∧ ∀ t, U.eval t / V.eval t = A t / B t)
    (par : ∀ t, A (-t) / B (-t) = A t / B t)
    (la : Tendsto A atTop (𝓝 c)) (lb : Tendsto B atTop (𝓝 c))
    (mix : ∀ᶠ s in atTop, 0 ≤ e s ∧ e s ≤ tiltedMean (p '' P) u f s ∧
      A s = c + a^2 * tiltedMean (p '' P) u f s + 2*a*(1-a)*e s ∧
      B s = c + b^2 * tiltedMean (p '' P) u f s + 2*b*(1-b)*e s) :
    Splits (K-K) := by
  rcases split_or_tilt hK sum k v dq d kt vt nt hc lo base hi hf u with split | ⟨r,hr,bound⟩
  · exact split
  obtain ⟨U,V,nz,id⟩ := rat
  exfalso
  refine Edge.no_two_scales (D := tiltedMean (p '' P) u f) (e := e) nz id par hc la lb
    hb ab ha hr ?_
  filter_upwards [mix,bound] with s h l
  exact ⟨h.1,h.2.1,l,h.2.2⟩

end Matheron.Boundary
