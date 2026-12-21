import ScaleGrowth
import AngularPatch

/-! Move the geometric inequalities to the good dates used for
the local band argument. Only the single lower test is required. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

open Matheron.Surface

variable {K : Set E} (hK : Body K)

theorem chord_window {B V a b : ℝ} (pB : 0 < B) (hv : 2 ≤ V)
    (pa : 0 < a) (pb : 0 < b) :
    ∃ C s₀ : ℝ, 0 < C ∧ ∀ n : E, ‖n‖ = 1 → ∀ s ≥ s₀, GoodScale (surface (body hK)) B V n s →
      ∃ r l : ℝ, 0 < r ∧ 0 < l ∧ r*l = Real.exp (-s) ∧
        (surface (body hK)).real (ball n r) ≤ l ∧ l ≤ (surface (body hK)).real (closedBall n r) ∧
        ∀ h : ℝ, a*Real.exp (-s) ≤ h → h ≤ b*Real.exp (-s) →
        chordDiameter K n h / l ≤ 4*(1+b) ∧
        (1/8)*min (1/B) a/V^8 ≤ chordDiameter K n (h/V^9) / l ∧
        ∀ U : ℝ, 0 < U → chordDiameter K n (h*U^9)/l ≤ C * max 1 (U^8) := by
  obtain ⟨δ,pδ,sm,cap⟩ := uniform_chords hK
  obtain ⟨C,pC,grow⟩ := profile_growth hK pB pb
  let d := min (δ/b) (δ * (surface (body hK)).real univ / (B*(3/δ)^8))
  refine ⟨C,1-Real.log d,pC,fun n hn s hs good => ?_⟩
  obtain ⟨r,l,pr,scale,up,closed,test,low⟩ := good
  have pl : 0 < l := pos_of_mul_pos_right ((Real.exp_pos _).trans_eq scale.symm) pr.le
  have pm : 0 < (surface (body hK)).real univ := pl.trans_le (closed.trans (measureReal_mono (subset_univ _)))
  have pd : 0 < d := by unfold d; positivity
  have tiny : r*l < d := by
    rw [scale]
    exact (Real.exp_lt_exp.mpr (by linarith : -s < Real.log d)).trans_eq (Real.exp_log pd)
  have sr := small_radius hK hn pδ (by linarith) pB pl test (tiny.trans_le (min_le_right _ _))
  refine ⟨r,l,pr,pl,scale,up,closed,fun h qlo qhi => ?_⟩
  rw [← scale] at qlo qhi
  have ph : 0 < h := lt_of_lt_of_le (by positivity) qlo
  have sh : h ≤ δ := by
    have e := (lt_div_iff₀ pb).mp (tiny.trans_le (min_le_left _ _))
    linarith
  have v : 1 ≤ V := by linarith
  have pv : 0 < V := by linarith
  have small : r/V ≤ r := div_le_self pr.le v
  have deep : h/V^9 ≤ h := div_le_self ph.le (one_le_pow₀ v)
  have top := (cap n hn h r ph sh pr sr.le _ (ball_window hn pr (sr.le.trans sm))).2
  have bot := (cap n hn (h/V^9) (r/V) (by positivity) (deep.trans sh) (by positivity)
    (small.trans sr.le) _ (ball_window hn (by positivity) (small.trans (sr.le.trans sm)))).1
  obtain ⟨t,w⟩ := chord_bounds pr pl pv pB (by norm_num : (0:ℝ) ≤ 1/8)
    (by norm_num : (0:ℝ) ≤ 4) qlo qhi up low top bot
  refine ⟨t,w,fun U pU => ?_⟩
  rcases le_total 1 U with one | one
  · rw [max_eq_right (one_le_pow₀ one)]
    exact grow n hn r l h pr pl ph qhi closed test U one
  · have le := pow_le_one₀ pU.le one (n := 9)
    have hi := (mul_le_of_le_one_right ph.le le).trans qhi
    rw [max_eq_left (pow_le_one₀ pU.le one)]
    simpa only [one_pow,mul_one] using
      grow n hn r l (h*U^9) pr pl (by positivity) hi closed test 1 le_rfl

end Matheron.Contact
