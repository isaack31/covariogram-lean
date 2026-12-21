import TiltSupport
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

/-- Transport a variable density to a contracted copy of the base.
The gain is required only at the contraction ratio actually used. -/
theorem tilted_transfer {D : Set Plane} (hD : Body D) (u : Plane) {f : Plane → ℝ}
    (hi : IntegrableOn f D) (pos : ∀ x ∈ D, 0 ≤ f x)
    {y : Plane} (hy : y ∈ D) {ε : ℝ} (he : 0 < ε)
    {r : ℝ} (hr : 0 < r) (z : Plane)
    (move : ∀ x ∈ D, r • x + z ∈ D ∧ ⟪u,x⟫ ≤ ⟪u,r • x + z⟫)
    {F : Plane → ℝ} (j : IntegrableOn F D) (nn : ∀ x ∈ D, 0 ≤ F x)
    {s : ℝ} (hs : 2 ≤ s)
    (gain : ∀ x ∈ D, ε * F x * s⁻¹ ≤ f (r • ((1-s⁻¹) • x+s⁻¹ • y)+z)) :
    Real.exp (⟪u,y⟫ - hD.support 0 u) * ε * r^2 / 4 * tiltedMean D u F s ≤
      s * tiltedMean D u f s := by
  let C := Real.exp (⟪u,y⟫ - hD.support 0 u) * ε
  have cp : 0 < C := mul_pos (Real.exp_pos _) he
  have sp : 0 < s := by linarith
  let a := 1 - s⁻¹
  let b := r • (s⁻¹ • y)+z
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
  have ipt : Integrable (fun x => g ((a*r) • x + b)) := (ig.comp_add_right b).comp_smul (mul_pos ap hr).ne'
  let H (x : Plane) := w x * F x
  have iw : Integrable (D.indicator H) :=
    (integrable_indicator_iff meas).mpr (j.continuousOn_mul cm.continuousOn hD.compact)
  have step : C * (∫ x in D, H x) ≤ s * (((a*r)^2)⁻¹ * ∫ x in D, W x) := by
    calc
      _ = ∫ x, C * D.indicator H x := by rw [integral_const_mul,integral_indicator meas]
      _ ≤ ∫ x, s * g ((a*r) • x + b) := by
        apply integral_mono (iw.const_mul C) (ipt.const_mul s)
        intro x
        change C * D.indicator H x ≤ s * g ((a*r) • x + b)
        by_cases hx : x ∈ D
        · have sup := hD.le_support 0 u hx
          rw [sub_zero] at sup
          let m := (1-s⁻¹) • x + s⁻¹ • y
          have mm : m ∈ D := hD.convex hx hy ap.le ip.le (sub_add_cancel _ _)
          have eq : r • m+z = (a*r) • x+b := by
            simp only [m,b,a,smul_add,smul_smul,add_assoc,mul_comm r]
          obtain ⟨mem,rise⟩ := move m mm
          have small := gain x hx
          rw [← eq]
          have cmp : Real.exp (⟪u,y⟫ - hD.support 0 u) * w x ≤ w (r • m+z) := by
            refine le_trans (b := w m) ?_ ?_
            · unfold w m
              rw [← Real.exp_add,Real.exp_le_exp,inner_add_right,real_inner_smul_right,
                real_inner_smul_right,real_inner_smul_left,real_inner_smul_left]
              have ident : (1-s⁻¹)*(s*⟪u,x⟫) + s⁻¹*(s*⟪u,y⟫) =
                  s*⟪u,x⟫ - ⟪u,x⟫ + ⟪u,y⟫ := by field_simp
              rw [ident]
              change ⟪u,x⟫ ≤ hD.support 0 u at sup
              linarith
            · unfold w
              rw [real_inner_smul_left,real_inner_smul_left]
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left rise sp.le)
          rw [indicator_of_mem hx]
          unfold g
          rw [indicator_of_mem mem]
          unfold W C H
          calc
            _ = s * ((Real.exp (⟪u,y⟫ - hD.support 0 u) * w x) * (ε*F x*s⁻¹)) := by
              field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul cmp small
              (mul_nonneg (mul_nonneg he.le (nn _ hx)) ip.le) (Real.exp_pos _).le) sp.le
        · rw [indicator_of_notMem hx,mul_zero]
          exact mul_nonneg sp.le (indicator_nonneg
            (fun z hz => mul_nonneg (Real.exp_pos _).le (pos z hz)) _)
      _ = _ := by
        rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume
          (fun x => g (x+b)) (a*r) (hR := (mul_pos ap hr).le),integral_add_right_eq_self,
          finrank_euclideanSpace_fin,smul_eq_mul]
        unfold g
        rw [integral_indicator meas]
  unfold tiltedMean
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right (hD.laplace_pos _)]
  have l := mul_le_mul_of_nonneg_right step (sq_nonneg (a*r))
  have eq : s * (((a*r)^2)⁻¹ * ∫ x in D, W x) * (a*r)^2 = s * ∫ x in D, W x := by field_simp
  rw [eq] at l
  refine le_trans ?_ l
  have aa : r^2 / 4 ≤ (a*r) ^ 2 := by
    rw [mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right (show 1 / 4 ≤ a ^ 2 by nlinarith) (sq_nonneg r)]
  have posH : 0 ≤ ∫ x in D, H x := setIntegral_nonneg hD.compact.measurableSet
    (fun x hx => mul_nonneg (Real.exp_pos _).le (nn _ hx))
  change C * r^2 / 4 * (∫ x in D, H x) ≤ _
  linarith only [mul_le_mul_of_nonneg_left aa (mul_nonneg cp.le posH)]

/-- Follow the contraction with any homothety preserving the base and
not decreasing height. This allows a single supporting fibre to supply
a segment on the contracted copy of the base. -/
theorem tilted_lower_after {D : Set Plane} (hD : Body D) (u : Plane) {f : Plane → ℝ}
    (hi : IntegrableOn f D) (pos : ∀ x ∈ D, 0 ≤ f x)
    {y : Plane} (hy : y ∈ D) {ε : ℝ} (he : 0 < ε)
    {r : ℝ} (hr : 0 < r) (z : Plane)
    (move : ∀ x ∈ D, r • x + z ∈ D ∧ ⟪u,x⟫ ≤ ⟪u,r • x + z⟫)
    (gain : ∀ x ∈ D, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ε*t ≤ f (r • ((1-t) • x+t • y)+z)) :
    ∀ s : ℝ, 2 ≤ s →
      Real.exp (⟪u,y⟫ - hD.support 0 u) * ε * r^2 / 4 ≤ s * tiltedMean D u f s := by
  intro s hs
  have sp : 0 < s := by linarith
  have i : IntegrableOn (fun _ : Plane => (1:ℝ)) D :=
    integrableOn_const hD.compact.measure_lt_top.ne
  have e : tiltedMean D u (fun _ => 1) s = 1 := by
    simp only [tiltedMean,mul_one]
    exact div_self (hD.laplace_pos _).ne'
  have step := tilted_transfer hD u hi pos hy he hr z move i (fun _ _ => zero_le_one) hs
    (fun x hx => by
      rw [mul_one]
      exact gain _ hx _ (inv_pos.mpr sp).le (inv_le_one_of_one_le₀ (by linarith)))
  rwa [e,mul_one] at step

theorem tilted_lower_at {D : Set Plane} (hD : Body D) (u : Plane) {f : Plane → ℝ}
    (hi : IntegrableOn f D) (pos : ∀ x ∈ D, 0 ≤ f x)
    {y : Plane} (hy : y ∈ D) {ε : ℝ} (he : 0 < ε)
    (gain : ∀ x ∈ D, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ε*t ≤ f ((1-t) • x+t • y)) :
    ∀ s : ℝ, 2 ≤ s →
      Real.exp (⟪u,y⟫ - hD.support 0 u) * ε / 4 ≤ s * tiltedMean D u f s := by
  simpa only [one_smul,add_zero,one_pow,mul_one] using tilted_lower_after hD u hi pos hy he
    zero_lt_one 0 (fun x hx => by simpa using hx) (by simpa only [one_smul,add_zero] using gain)

theorem tilted_lower {D : Set Plane} (hD : Body D) (u : Plane) {f : Plane → ℝ}
    (hi : IntegrableOn f D) (pos : ∀ x ∈ D, 0 ≤ f x)
    {y : Plane} (hy : y ∈ D) {ε : ℝ} (he : 0 < ε)
    (gain : ∀ x ∈ D, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ε*t ≤ f ((1-t) • x+t • y)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in atTop, c ≤ s * tiltedMean D u f s := by
  let C := Real.exp (⟪u,y⟫ - hD.support 0 u) * ε
  have cp : 0 < C := mul_pos (Real.exp_pos _) he
  exact ⟨C/4,by positivity,(eventually_ge_atTop (2:ℝ)).mono fun s hs =>
    tilted_lower_at hD u hi pos hy he gain s hs⟩

/-- The same positive lower bound works even for a moving direction. -/
theorem uniform_tilted_lower {D : Set Plane} (hD : Body D) {f : Plane → ℝ}
    (hi : IntegrableOn f D) (pos : ∀ x ∈ D, 0 ≤ f x)
    {y : Plane} (hy : y ∈ D) {ε : ℝ} (he : 0 < ε)
    (gain : ∀ x ∈ D, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ε*t ≤ f ((1-t) • x+t • y))
    {U : Set Plane} (compact : IsCompact U) (ne : U.Nonempty) :
    ∃ c > 0, ∀ u ∈ U, ∀ s : ℝ, 2 ≤ s → c ≤ s * tiltedMean D u f s := by
  let k (u : Plane) := Real.exp (⟪u,y⟫ - hD.support 0 u) * ε / 4
  have cont : Continuous k := by unfold k; fun_prop
  obtain ⟨v,_,least⟩ := compact.exists_isMinOn ne cont.continuousOn
  refine ⟨k v,by unfold k; positivity,fun u hu s hs => ?_⟩
  exact le_trans (least hu)
    (tilted_lower_at hD u hi pos hy he gain s hs)

variable {K P Q : Set E₆} {p : E₆ →ₗ[ℝ] Plane}
  {T : Set ↥(directions P ⊓ directions Q : Submodule ℝ E₆)} {c : ℝ}

/-- The integrable function f on the projected base is the actual
excess of the thickened section over the lower bound. -/
theorem split_or_compact_mean (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (d : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 2)
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    (hc : 0 < c) (lo : ∀ x ∈ P, c ≤ area P T x)
    (base : Body (p '' P)) {f : Plane → ℝ} (hi : IntegrableOn f (p '' P))
    (hf : ∀ x ∈ P, f (p x) = area P T x - c)
    {U : Set Plane} (compact : IsCompact U) (ne : U.Nonempty) :
    Splits (K-K) ∨ ∃ b : ℝ, 0 < b ∧ ∀ u ∈ U, ∀ s : ℝ, 2 ≤ s →
      b ≤ s * tiltedMean (p '' P) u f s := by
  rcases split_or_linear_excess hK sum k v dq d kt vt nt hc lo with split | ⟨y,hy,ε,he,gain⟩
  · exact Or.inl split
  right
  refine uniform_tilted_lower base hi ?_ (mem_image_of_mem p hy) he ?_ compact ne
  · rintro _ ⟨x,hx,rfl⟩
    rw [hf _ hx]
    exact sub_nonneg.mpr (lo _ hx)
  · rintro _ ⟨x,hx,rfl⟩ t ht ht'
    rw [← map_smul,← map_smul,← map_add,hf _ (v hx hy (sub_nonneg.mpr ht') ht
      (sub_add_cancel _ _))]
    linarith only [gain x hx t ht ht']

theorem split_or_tilt (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (d : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 2)
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    (hc : 0 < c) (lo : ∀ x ∈ P, c ≤ area P T x)
    (base : Body (p '' P)) {f : Plane → ℝ} (hi : IntegrableOn f (p '' P))
    (hf : ∀ x ∈ P, f (p x) = area P T x - c) (u : Plane) :
    Splits (K-K) ∨ ∃ b : ℝ, 0 < b ∧ ∀ᶠ s in atTop, b ≤ s * tiltedMean (p '' P) u f s := by
  rcases split_or_compact_mean hK sum k v dq d kt vt nt hc lo base hi hf
    (show IsCompact ({u} : Set Plane) from isCompact_singleton) (singleton_nonempty _) with sp | ⟨b,hb,bd⟩
  · exact .inl sp
  exact .inr ⟨b,hb,(eventually_ge_atTop (2:ℝ)).mono fun s hs => bd u rfl s hs⟩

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
