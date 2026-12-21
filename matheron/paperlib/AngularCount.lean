import AngularRadius
import Mathlib.Data.Int.Interval

/-! Counting failures of the reduced radius tests at integer midpoints. -/
open MeasureTheory Set Metric
namespace Matheron.Contact

/-- Cut at the witness of the latest failure. Earlier failures cost only
the variation before the cut. This avoids a covering by tripled intervals. -/
theorem backward_count (S : Finset ℤ) (f : ℝ → ℝ) (mono : Monotone f) (lo hi : ℝ)
    (range : lo ≤ hi) (cap : ∀ i ∈ S, f i ≤ hi)
    (pay : ∀ i ∈ S, ∃ t : ℝ, t < i ∧ lo ≤ f t ∧ i - t + 1 ≤ 2*(f i - f t)) :
    (S.card : ℝ) ≤ 2*(hi-lo) := by
  induction S using Finset.strongInductionOn generalizing hi with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|ne
    · rw [h,Finset.card_empty,Nat.cast_zero]; linarith
    let i := S.max' ne
    have mem : i ∈ S := S.max'_mem ne
    obtain ⟨t,lt,low,cost⟩ := pay i mem
    let p : ℤ → Prop := fun j => (j:ℝ) ≤ t
    let _ : DecidablePred p := fun j => inferInstanceAs (Decidable ((j:ℝ) ≤ t))
    have less : S.filter p ⊂ S := Finset.filter_ssubset.mpr ⟨i,mem,lt.not_ge⟩
    have rest := ih _ less (f t) low
      (fun j hj => mono (show (j:ℝ) ≤ t from (Finset.mem_filter.mp hj).2))
      (fun j hj => pay j (Finset.mem_filter.mp hj).1)
    have sub : S.filter (fun j => ¬ p j) ⊆ Finset.Ioc ⌊t⌋ i := by
      intro j hj
      obtain ⟨h,no⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_Ioc.mpr ⟨Int.floor_lt.mpr (lt_of_not_ge no), S.le_max' j h⟩
    have card := Finset.card_le_card sub
    rw [Int.card_Ioc] at card
    have num : ((i - ⌊t⌋).toNat : ℝ) = (i:ℝ) - ⌊t⌋ := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_lt.mpr lt).le),
        Int.cast_sub]
    have bound := Nat.cast_le (α := ℝ) |>.mpr card
    rw [num] at bound
    rw [← Finset.card_filter_add_card_filter_not p,Nat.cast_add]
    linarith only [rest,bound,Int.lt_floor_add_one t,cost,cap i mem]

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [IsFiniteMeasure μ] {x : X}

/-- One centre at all real times, allowing jumps of the ball measure. -/
structure RadiusTrack (μ : Measure X) (x : X) where
  r : ℝ → ℝ
  l : ℝ → ℝ
  pos : ∀ s, 0 < r s
  mass : ∀ s, 0 < l s
  scale : ∀ s, r s * l s = Real.exp (-s)
  lower : ∀ s, μ.real (ball x (r s)) ≤ l s
  upper : ∀ s, l s ≤ μ.real (closedBall x (r s))

namespace RadiusTrack

theorem exists_track [OpensMeasurableSpace X] (m : 0 < μ.real univ) (x : X) :
    Nonempty (RadiusTrack μ x) := by
  choose r pos lo hi using fun s : ℝ => balanced_radius μ m x (Real.exp_pos (-s))
  exact ⟨r,fun s => Real.exp (-s)/r s,pos,fun s => div_pos (Real.exp_pos _) (pos s),
    fun s => mul_div_cancel₀ _ (pos s).ne',lo,hi⟩

variable (T : RadiusTrack μ x)

noncomputable def index (s : ℝ) := -Real.log (T.l s)

theorem compare {s t : ℝ} (lt : T.r s < T.r t) : T.l s ≤ T.l t :=
  (T.upper s).trans ((measureReal_mono (closedBall_subset_ball lt)).trans (T.lower t))

theorem mono : Monotone T.index := by
  intro s t st
  apply neg_le_neg
  apply Real.log_le_log (T.mass t)
  by_contra! bad
  have cmp := le_of_not_gt (fun lt => bad.not_ge (T.compare lt))
  have small := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos cmp bad (T.mass s).le (T.pos t)
  rw [T.scale,T.scale] at small
  exact small.not_ge (Real.exp_le_exp.mpr (neg_le_neg st))

theorem floor_bound (s : ℝ) : -Real.log (μ.real univ) ≤ T.index s :=
  neg_le_neg (Real.log_le_log (T.mass s)
    ((T.upper s).trans (measureReal_mono (subset_univ _))))

theorem increment {s t : ℝ} (st : s ≤ t) : T.index t - T.index s ≤ t - s := by
  have d : T.r t ≤ T.r s := by
    by_contra! bad
    have small := mul_lt_mul_of_lt_of_le_of_pos_of_nonneg bad (T.compare bad)
      (T.mass s) (T.pos t).le
    rw [T.scale,T.scale] at small
    exact small.not_ge (Real.exp_le_exp.mpr (neg_le_neg st))
  have eq (z : ℝ) : Real.log (T.r z) + Real.log (T.l z) = -z := by
    rw [← Real.log_mul (T.pos z).ne' (T.mass z).ne',T.scale,Real.log_exp]
  unfold index
  linarith only [eq s,eq t,Real.log_le_log (T.pos t) d]

theorem upper_jump {s U A : ℝ} (pu : 0 < U) (pa : 0 < A)
    (bad : A * T.l s < μ.real (ball x (U*T.r s))) :
    Real.log A ≤ T.index s - T.index (s-Real.log (U*A)) := by
  let t := s-Real.log (U*A)
  have size : A * T.l s ≤ T.l t := by
    rcases le_or_gt (U*T.r s) (T.r t) with le|gt
    · exact bad.le.trans ((measureReal_mono (ball_subset_ball le)).trans (T.lower t))
    apply le_of_mul_le_mul_left _ (T.pos t)
    refine (mul_le_mul_of_nonneg_right gt.le (mul_pos pa (T.mass s)).le).trans ?_
    unfold t
    rw [T.scale,show -(s-Real.log (U*A)) = -s + Real.log (U*A) by ring,
      Real.exp_add,Real.exp_log (mul_pos pu pa),← T.scale]
    exact le_of_eq (by ring)
  have le := Real.log_le_log (mul_pos pa (T.mass s)) size
  rw [Real.log_mul pa.ne' (T.mass s).ne'] at le
  change Real.log A ≤ -Real.log (T.l s) - -Real.log (T.l t)
  linarith

theorem lower_jump {s U A : ℝ} (pu : 0 < U) (pa : 0 < A)
    (bad : μ.real (ball x (T.r s/U)) < T.l s / A) :
    Real.log A ≤ T.index (s+Real.log (U*A)) - T.index s := by
  let t := s+Real.log (U*A)
  have size : T.l t ≤ T.l s / A := by
    rcases lt_or_ge (T.r t) (T.r s/U) with lt|ge
    · exact (T.upper t).trans ((measureReal_mono (closedBall_subset_ball lt)).trans bad.le)
    apply le_of_mul_le_mul_left _ (T.pos t)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ge (div_pos (T.mass s) pa).le)
    unfold t
    rw [T.scale,show -(s+Real.log (U*A)) = -s - Real.log (U*A) by ring,
      Real.exp_sub,Real.exp_log (mul_pos pu pa),← T.scale]
    exact le_of_eq (by ring)
  have le := Real.log_le_log (T.mass t) size
  rw [Real.log_div (T.mass s).ne' pa.ne'] at le
  change Real.log A ≤ -Real.log (T.l t) - -Real.log (T.l s)
  linarith

private theorem window {U K : ℝ} (hu : 2 ≤ U) (hk : Real.exp 1 ≤ K) :
    0 < Real.log (U*(K*U^8)) ∧ Real.log (U*(K*U^8)) + 1 ≤ 2*Real.log (K*U^8) := by
  have p : 0 < U := by linarith
  have q := (Real.exp_pos _).trans_le hk
  have l := Real.log_pos (show 1 < U by linarith)
  have m := Real.log_le_log (Real.exp_pos _) hk
  rw [Real.log_exp] at m
  rw [Real.log_mul p.ne' (by positivity),Real.log_mul q.ne' (by positivity),Real.log_pow]
  norm_num
  constructor <;> linarith

/-- Linear count of dates at which an upper test fails at some multiplier
or the lower test fails at the single prescribed multiplier V. -/
theorem reduced_count (S : Finset ℤ) {K V J : ℝ}
    (hk : Real.exp 1 ≤ K) (hv : 2 ≤ V) (range : -Real.log (μ.real univ) ≤ J)
    (cap : ∀ i ∈ S, T.index (i+1/2) ≤ J)
    (fail : ∀ i ∈ S, (∃ U : ℝ, 2 ≤ U ∧
        K*U^8*T.l (i+1/2) < μ.real (ball x (U*T.r (i+1/2)))) ∨
      μ.real (ball x (T.r (i+1/2)/V)) < T.l (i+1/2) / (K*V^8)) :
    (S.card : ℝ) ≤ 4*(J + Real.log (μ.real univ)) + 2*Real.log (V*(K*V^8)) := by
  classical
  let P (i : ℤ) := ∃ U : ℝ, 2 ≤ U ∧
    K*U^8*T.l (i+1/2) < μ.real (ball x (U*T.r (i+1/2)))
  have pk := (Real.exp_pos _).trans_le hk
  have high := backward_count (S.filter P) (fun t => T.index (t+1/2))
    (fun _ _ h => T.mono (add_le_add_left h _)) _ _ range
    (fun i hi => cap i (Finset.mem_filter.mp hi).1)
  have up : ((S.filter P).card : ℝ) ≤ 2*(J - -Real.log (μ.real univ)) := by
    apply high
    intro i hi
    obtain ⟨U,hu,bad⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨pos,len⟩ := window hu hk
    have jump := T.upper_jump (show 0 < U by linarith) (by positivity : 0 < K*U^8) bad
    refine ⟨i - Real.log (U*(K*U^8)),by linarith,T.floor_bound _,?_⟩
    rw [show (i:ℝ) - Real.log (U*(K*U^8)) + 1/2 =
      i + 1/2 - Real.log (U*(K*U^8)) by ring]
    linarith only [len,jump]
  let D := S.filter (fun i => ¬ P i)
  let b := Real.log (V*(K*V^8))
  have pb : 0 < b := (window hv hk).1
  have down : (D.card : ℝ) ≤ 2*(Real.log (μ.real univ) - -(J+b)) := by
    rw [← Finset.card_image_of_injective D (neg_injective (G := ℤ))]
    apply backward_count _ (fun t => -T.index (-t+1/2))
      (fun _ _ h => neg_le_neg (T.mono (add_le_add_left (neg_le_neg h) _))) _ _ (by linarith)
    · intro i _
      exact neg_le.mp (T.floor_bound _)
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨mem,no⟩ := Finset.mem_filter.mp hi
      have bad := (fail i mem).resolve_left no
      have jump := T.lower_jump (show 0 < V by linarith) (by positivity : 0 < K*V^8) bad
      have inc := T.increment (show (i:ℝ)+1/2 ≤ i+1/2+b by linarith)
      have len : b + 1 ≤ 2 * Real.log (K*V^8) := (window hv hk).2
      rw [Int.cast_neg]
      refine ⟨-(i:ℝ)-b,by linarith,?_,?_⟩
      · rw [show -(-(i:ℝ)-b)+1/2 = i+1/2+b by ring]
        linarith only [inc,cap i mem]
      · rw [neg_neg,show -(-(i:ℝ)-b)+1/2 = i+1/2+b by ring]
        change Real.log (K*V^8) ≤ T.index (i+1/2+b) - T.index (i+1/2) at jump
        linarith only [len,jump]
  rw [← Finset.card_filter_add_card_filter_not P,Nat.cast_add]
  change ((S.filter P).card : ℝ) + D.card ≤ 4*(J + Real.log (μ.real univ)) + 2*b
  linarith only [up,down]

end RadiusTrack

end Matheron.Contact
