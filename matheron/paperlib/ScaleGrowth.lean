import PlanarChords

/-! The upper tests alone control the whole rescaled chord. Large radii
can be enlarged once more to capture the entire unit circle. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

open Matheron.Surface

variable {K : Set E} (hK : Body K)

include hK in
theorem chordDiameter_le (n : E) (h : ℝ) : chordDiameter K n h ≤ diam K :=
  Metric.diam_mono (fun _ hx => hx.1) hK.compact.isBounded

theorem surface_ball {n : E} (hn : ‖n‖ = 1) {r : ℝ} (big : 3 ≤ r) :
    (surface (body hK)).real univ = (surface (body hK)).real (ball n r) := by
  apply congrArg ENNReal.toReal
  apply surface_congr hK
  intro v hv
  refine ⟨fun _ => ?_,fun _ => mem_univ _⟩
  rw [mem_ball,dist_eq_norm]
  exact (norm_sub_le v n).trans_lt (by linarith)

theorem small_radius {n : E} (hn : ‖n‖ = 1) {r l δ B : ℝ}
    (pd : 0 < δ) (sd : δ ≤ 1) (pb : 0 < B) (pl : 0 < l)
    (up : ∀ T : ℝ, 2 ≤ T → (surface (body hK)).real (ball n (T*r)) ≤ B*T^8*l)
    (tiny : r*l < δ * (surface (body hK)).real univ / (B*(3/δ)^8)) : r < δ := by
  by_contra! h
  have two : (2 : ℝ) ≤ 3/δ := (le_div_iff₀ pd).mpr (by linarith)
  have large : 3 ≤ 3/δ*r :=
    calc
      _ = 3/δ*δ := (div_mul_cancel₀ _ pd.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have bd := (surface_ball hK hn large).trans_le (up _ two)
  have m := mul_le_mul_of_nonneg_left bd pd.le
  have w := mul_le_mul_of_nonneg_right h (show 0 ≤ B*(3/δ)^8*l by positivity)
  linarith only [m,w,(lt_div_iff₀ (by positivity)).mp tiny]

/-- At depth h times U to the ninth the normalized width is at most
a constant times U to the eighth. The estimate includes depths beyond
the body and requires no linear lower density at the moving normal. -/
theorem profile_growth {B b : ℝ} (pb : 0 < B) (pos : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : E, ‖n‖ = 1 → ∀ r l h : ℝ, 0 < r → 0 < l → 0 < h →
      h ≤ b*(r*l) → l ≤ (surface (body hK)).real (closedBall n r) →
      (∀ T : ℝ, 2 ≤ T → (surface (body hK)).real (ball n (T*r)) ≤ B*T^8*l) →
      ∀ U : ℝ, 1 ≤ U → chordDiameter K n (h*U^9)/l ≤ C*U^8 := by
  obtain ⟨δ,pδ,sm,cap⟩ := uniform_chords hK
  let M := (surface (body hK)).real univ
  let A := B*(3/δ)^8
  let C := max (diam K*A/M) (max (diam K*b) (4*(A+b)))
  have ca : 4*(A+b) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have pA : 0 < A := by unfold A; positivity
  refine ⟨C,lt_of_lt_of_le (by positivity) ca,fun n hn r l h pr pl ph hi mass up U one => ?_⟩
  have pm : 0 < M := pl.trans_le (mass.trans (measureReal_mono (subset_univ _)))
  have pU : 0 < U := zero_lt_one.trans_le one
  have weight : 0 ≤ l*U^8 := by positivity
  let T := 3/δ*U
  have big : 2 ≤ 3/δ := (le_div_iff₀ pδ).mpr (by linarith)
  have tu : U ≤ T := le_mul_of_one_le_left pU.le (by linarith)
  have test : (surface (body hK)).real (ball n (T*r)) ≤ A * (l*U^8) := by
    refine (up T (by unfold T; nlinarith)).trans_eq ?_
    unfold T A
    ring
  have depth : h*U^9 ≤ b*(l*U^8)*(U*r) := by
    exact (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ U^9)).trans_eq (by ring)
  rw [div_le_iff₀ pl,show C*U^8*l = C*(l*U^8) by ring]
  rcases le_or_gt (U*r) δ with sr | large
  · rcases le_or_gt (h*U^9) δ with sh | deep
    · have low := (cap n hn _ _ (by positivity) sh (by positivity) sr
        _ (ball_window hn (by positivity) (sr.trans sm))).2
      have m := (measureReal_mono (μ := surface (body hK)) (show ball n (U*r) ⊆ ball n (T*r) from
        ball_subset_ball (mul_le_mul_of_nonneg_right tu pr.le))).trans test
      have hq := (div_le_iff₀ (by positivity : 0 < U*r)).mpr depth
      exact low.trans (by linarith only [m,hq,mul_le_mul_of_nonneg_right ca weight])
    · have high : 1 ≤ b*(l*U^8) :=
        le_of_mul_le_mul_right (by rw [one_mul]; exact sr.trans (deep.le.trans depth))
          (by positivity : 0 < U*r)
      have cb : diam K*b ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      exact (chordDiameter_le hK _ _).trans (by
        linarith only [mul_le_mul_of_nonneg_left high (diam_nonneg (s := K)),
          mul_le_mul_of_nonneg_right cb weight])
  · have far : 3 ≤ T*r := by
      unfold T
      rw [mul_assoc,div_mul_eq_mul_div,le_div_iff₀ pδ]
      linarith
    have low : M ≤ A*(l*U^8) := (surface_ball hK hn far).trans_le test
    have hiC : diam K*A/M ≤ C := le_max_left _ _
    apply (chordDiameter_le hK _ _).trans
    apply le_of_mul_le_mul_right _ pm
    linarith only [mul_le_mul_of_nonneg_left low (diam_nonneg (s := K)),
      mul_le_mul_of_nonneg_right ((div_le_iff₀ pm).mp hiC) weight]

end Matheron.Contact
