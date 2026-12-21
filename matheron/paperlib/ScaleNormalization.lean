import GoodChordProfiles

/-! Any balanced pair of radius and mass gives the same normalization,
including directions where a sphere contains an atom. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

open Matheron.Surface

theorem scale_unique {μ : Measure E} [IsFiniteMeasure μ]
    {s r r' l l' : ℝ} {n : E}
    (p : 0 < r) (e : r*l = Real.exp (-s))
    (lo : μ.real (ball n r) ≤ l) (hi : l ≤ μ.real (closedBall n r))
    (p' : 0 < r') (e' : r'*l' = Real.exp (-s))
    (lo' : μ.real (ball n r') ≤ l') (hi' : l' ≤ μ.real (closedBall n r')) : r = r' ∧ l = l' := by
  have eq : Real.exp (-s) / r = l := by rw [← e,mul_div_cancel_left₀ _ p.ne']
  have eq' : Real.exp (-s) / r' = l' := by rw [← e',mul_div_cancel_left₀ _ p'.ne']
  have le := radius_dist μ (Real.exp_pos (-s)) p p' (x := n) (y := n)
    (by rwa [eq]) (by rwa [eq]) (by rwa [eq']) (by rwa [eq'])
  rw [dist_self] at le
  have same := dist_le_zero.mp le
  exact ⟨same,by rw [← eq,← eq',same]⟩

theorem GoodScale.upper_of_balanced {μ : Measure E} [IsFiniteMeasure μ]
    {B V s r l : ℝ} {n : E} (good : GoodScale μ B V n s)
    (pr : 0 < r) (scale : r*l = Real.exp (-s))
    (lo : μ.real (ball n r) ≤ l) (hi : l ≤ μ.real (closedBall n r)) :
    ∀ T : ℝ, 2 ≤ T → μ.real (ball n (T*r)) ≤ B*T^8*l := by
  obtain ⟨r',l',pr',scale',lo',hi',up,_⟩ := good
  obtain ⟨same,mass⟩ := scale_unique pr scale lo hi pr' scale' lo' hi'
  rwa [same,mass]

theorem balanced_growth {K : Set E} (hK : Body K) {B b : ℝ} (pB : 0 < B) (pb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V s r l h : ℝ} {n : E}, ‖n‖ = 1 →
      GoodScale (surface (body hK)) B V n s →
      0 < r → 0 < l → r*l = Real.exp (-s) →
      (surface (body hK)).real (ball n r) ≤ l →
      l ≤ (surface (body hK)).real (closedBall n r) →
      0 < h → h ≤ b*Real.exp (-s) → ∀ u > 0,
        rescaledChord K n h l u ∈ Icc 0 (chordEnvelope C u) := by
  obtain ⟨C,pC,grow⟩ := profile_growth hK pB pb
  refine ⟨C,pC,?_⟩
  intro V s r l h n hn good pr pl scale lo hi ph small u pu
  have up := good.upper_of_balanced pr scale lo hi
  rw [← scale] at small
  refine ⟨div_nonneg diam_nonneg pl.le,?_⟩
  rcases le_total u 1 with su | su
  · have le := (mul_le_of_le_one_right ph.le su).trans small
    have est := grow n hn r l (h*u) pr pl (mul_pos ph pu) le hi up 1 le_rfl
    simpa only [one_pow,mul_one,rescaledChord,chordEnvelope,
      max_eq_left (Real.rpow_le_one pu.le su (by norm_num : (0:ℝ) ≤ 8/9))] using est
  · let U := u ^ ((↑(9:ℕ) : ℝ)⁻¹)
    have one : 1 ≤ U := Real.one_le_rpow su (by positivity)
    have eq : U^8 = u^((8:ℝ)/9) := by
      unfold U
      rw [← Real.rpow_mul_natCast pu.le]
      congr 1
      norm_num
    have ninth : U^9 = u := Real.rpow_inv_natCast_pow pu.le (by decide)
    have est := grow n hn r l h pr pl ph small hi up U one
    rw [ninth,eq] at est
    exact est.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) pC.le)

end Matheron.Contact
