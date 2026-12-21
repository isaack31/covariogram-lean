import RayCounts

/-! Transport on an arc of the unit circle of the support norm.
Levels are measured in units of π. On a short arc one of two consecutive
levels is free. Grouping n steps gives a uniform radius on a quarter
of a unit of arc length, including at collisions of arbitrary order. -/
open Set
noncomputable section
namespace Matheron.DoubleTilt

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- F t z is the restriction to the direction v t. The condition on
integer zeros concerns the product, so it passes to either factor. -/
structure RayArc (h : Seminorm ℝ E) (Λ : Set E) (v : ℝ → E) (F : ℝ → ℂ → ℂ) : Prop where
  unit : ∀ t, h (v t) = 1
  speed : ∀ s t, h (v s - v t) ≤ |s-t|
  gap : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → 2 ≤ h (x-y)
  phase : ∀ t (n : ℕ), F t n = 0 → (n:ℝ) • v t ∈ Λ
  zeros : ∀ t, RealZeros (F t)
  cont : Continuous (Function.uncurry F)

namespace RayArc
variable {h : Seminorm ℝ E} {Λ : Set E} {v : ℝ → E} {F : ℝ → ℂ → ℂ}
  {a b : ℝ} {n : ℕ}

private theorem distance {s t : ℝ} (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) :
    |s-t| ≤ |b-a| := by
  rcases le_total a b with l|r
  · rw [uIcc_of_le l] at hs ht
    rw [abs_sub_le_iff,abs_of_nonneg (sub_nonneg.mpr l)]
    exact ⟨sub_le_sub hs.2 ht.1,sub_le_sub ht.2 hs.1⟩
  rw [uIcc_of_ge r] at hs ht
  rw [abs_sub_le_iff,abs_sub_comm b,abs_of_nonneg (sub_nonneg.mpr r)]
  exact ⟨sub_le_sub hs.2 ht.1,sub_le_sub ht.2 hs.1⟩

theorem step (arc : RayArc h Λ v F) (small : (n:ℝ)*|b-a| ≤ 1/2) :
    rayCount (F a) n ≤ rayCount (F b) (n+1) := by
  by_contra! fail
  have x := (arc.zeros b).mono (Nat.le_succ n)
  have y := (arc.zeros a).mono (Nat.le_succ n)
  obtain ⟨s,hs,es⟩ := RealZeros.crossing arc.zeros arc.cont (x.trans_lt fail).ne'
  obtain ⟨t,ht,et⟩ := RealZeros.crossing arc.zeros arc.cont (fail.trans_le y).ne'
  have len (k : ℕ) (u : ℝ) : h ((k:ℝ) • v u) = k := by
    rw [map_smul_eq_mul,arc.unit,Real.norm_of_nonneg (Nat.cast_nonneg _),mul_one]
  have ne : (n:ℝ) • v s ≠ ((n+1:ℕ):ℝ) • v t := by
    intro e
    have same := congrArg h e
    rw [len,len,Nat.cast_succ] at same
    linarith
  have low := arc.gap _ (arc.phase s n es) _ (arc.phase t (n+1) et) ne
  rw [Nat.cast_succ,add_smul,one_smul,← sub_sub,← smul_sub] at low
  have high := low.trans (map_sub_le_add h _ _)
  rw [map_smul_eq_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),arc.unit] at high
  have bound := mul_le_mul_of_nonneg_left ((arc.speed s t).trans (distance hs ht))
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  linarith

private theorem split {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (le : |b-a| ≤ r+s) :
    ∃ c : ℝ, |c-a| ≤ r ∧ |b-c| ≤ s := by
  by_cases ok : |b-a| ≤ r
  · exact ⟨b,ok,by simpa using hs⟩
  rw [abs_sub_le_iff] at le ok
  rcases not_and_or.mp ok with p|p
  · refine ⟨a+r,?_,?_⟩ <;> rw [abs_sub_le_iff] <;> constructor <;> linarith
  refine ⟨a-r,?_,?_⟩ <;> rw [abs_sub_le_iff] <;> constructor <;> linarith

theorem quarter (arc : RayArc h Λ v F) (pos : 0 < n) (short : |b-a| ≤ 1/4) :
    rayCount (F a) n ≤ rayCount (F b) (2*n) := by
  have pn : (0:ℝ) < n := Nat.cast_pos.mpr pos
  have loop (k : ℕ) (hk : k ≤ n) (c : ℝ) (hc : |c-a| ≤ k / (4*(n:ℝ))) :
      rayCount (F a) n ≤ rayCount (F c) (n+k) := by
    induction k generalizing c with
    | zero =>
      simp only [Nat.cast_zero,zero_div,abs_nonpos_iff,sub_eq_zero] at hc
      rw [hc,Nat.add_zero]
    | succ k ih =>
      rw [Nat.cast_succ,add_div] at hc
      obtain ⟨d,hd,cd⟩ := split (by positivity) (by positivity) hc
      apply (ih (Nat.le_of_succ_le hk) d hd).trans
      apply arc.step
      apply (mul_le_mul_of_nonneg_left cd (Nat.cast_nonneg _)).trans
      rw [← mul_div_assoc,div_le_iff₀ (by positivity),Nat.cast_add]
      have kn : (k:ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_of_succ_le hk)
      linarith
  rw [two_mul]
  exact loop n le_rfl b (by rwa [show (n:ℝ)/(4*n) = 1/4 by field_simp])

theorem transport (arc : RayArc h Λ v F) (pos : 0 < n) (m : ℕ) (le : |b-a| ≤ (m:ℝ)/4) :
    rayCount (F a) n ≤ rayCount (F b) (2^m*n) := by
  induction m generalizing b with
  | zero =>
    simp only [Nat.cast_zero,zero_div,abs_nonpos_iff,sub_eq_zero] at le
    simp [le]
  | succ m ih =>
    rw [Nat.cast_succ,add_div] at le
    obtain ⟨c,ac,cb⟩ := split (by positivity) (by positivity) le
    rw [pow_succ',mul_assoc]
    exact (ih ac).trans (arc.quarter (by positivity) cb)

/-- A bound on the positive zeros at a single parameter gives a common
bound over any prescribed length. The reverse trip uses the larger disk. -/
theorem uniform (arc : RayArc h Λ v F) (pos : 0 < n)
    (bound : ∀ z, F a z = 0 → z.re < n) (m : ℕ) (le : |b-a| ≤ (m:ℝ)/4) :
    ∀ z, F b z = 0 → z.re < (↑(2^m*n : ℕ) : ℝ) := by
  apply (arc.zeros b).bound (by positivity)
  intro k
  let j := max k n
  have pj : 0 < j := pos.trans_le (le_max_right _ _)
  have big : n ≤ 2^m*j := le_trans (le_max_right k n) (Nat.le_mul_of_pos_left j (by positivity))
  have back := arc.transport (a := b) (b := a) pj m (by rwa [abs_sub_comm])
  rw [← (arc.zeros a).stable bound big] at back
  exact ((arc.zeros b).mono (le_max_left k n)).trans (back.trans (arc.transport pos m le))

end RayArc
end Matheron.DoubleTilt
