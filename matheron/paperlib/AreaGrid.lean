import ContactGrid
import MixedPlane
import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchel

/-! The area matrix of a pair of planar families. The slope
factorization is an explicit hypothesis, including on zero-area
entries. The mixed-area calculations use actual convex bodies. -/
open Set MeasureTheory ConvexBody Polynomial Matheron.Contact
open scoped Pointwise
noncomputable section
namespace Matheron.Mean

theorem area_dilates (U V : Figure) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    area (s • U + t • V) = area U * s^2 + 2 * mixed U V * s * t + area V * t^2 := by
  have sq (K : Figure) {a : ℝ} (h : 0 ≤ a) : area (a • K) = a^2 * area K := by
    rw [← diag (a • K),scale_right _ _ h,swap,scale_right _ _ h,diag]
    ring
  rw [area_sum,sq U hs,sq V ht,scale_right _ _ ht,swap,scale_right _ _ hs,swap V U]
  ring

variable {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ} {p : ι → ℝ[X]} {q : κ → ℝ[X]}
  {d e : ℕ}

/-- If one column slope is used twice, two rows at a single slope
already give a vanishing minor. Alternatively it suffices to repeat
one row shape on infinitely many slopes, with no bound on degrees. -/
theorem _root_.Matheron.Contact.same_slope {α β : Type*} {A : ι → α} {B : κ → β}
    {Z : α → β → ℝ}
    (fac : ∀ i j, Z (A i) (B j) = (p i).eval (y j) * (q j).eval (x i))
    {i r : ι} {j s : κ} (hx : x i = x r ∨ Recurs x A r) (hy : y j = y s) :
    Z (A i) (B j) * Z (A r) (B s) = Z (A i) (B s) * Z (A r) (B j) := by
  have step (k : ι) :
      Z (A k) (B s) * (q j).eval (x k) = Z (A k) (B j) * (q s).eval (x k) := by
    rw [fac, fac, hy]
    ring
  have h : Z (A r) (B s) * (q j).eval (x i) = Z (A r) (B j) * (q s).eval (x i) := by
    rcases hx with e|many
    · rw [e]
      exact step r
    have same : C (Z (A r) (B s)) * q j = C (Z (A r) (B j)) * q s := by
      apply eq_of_infinite_eval_eq
      refine many.mono ?_
      rintro _ ⟨k, hk, rfl⟩
      change A k = A r at hk
      change eval (x k) _ = eval (x k) _
      rw [eval_mul,eval_C,eval_mul,eval_C,← hk]
      exact step k
    simpa only [eval_mul,eval_C] using congrArg (eval (x i)) same
  rw [fac i j,fac i s,hy]
  linear_combination (p i).eval (y s) * h

/-- The two models can differ. The slopes need not determine the
indices, and the scales need not be continuous or strictly positive. -/
theorem one_scale_constant {U V : Figure} (hu : 0 < area U) (hv : 0 < area V)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (fac : ∀ i j, area (a i • U + b j • V) = (p i).eval (y j) * (q j).eval (x i))
    (dp : ∀ i, (p i).natDegree ≤ d) (dq : ∀ j, (q j).natDegree ≤ e)
    {r : ι} {s : κ} (row : Recurs x a r) (col : Recurs y b s) :
    (∀ i, a i = a r) ∨ ∀ j, b j = b s := by
  have nn : 0 ≤ mixed U V := mixedQuermassintegral_nonneg 0 U V
  exact quadratic_scales hu hv (mul_nonneg zero_le_two nn) ha hb
    (fun i j => (area_dilates U V (ha i) (hb j)).symm.trans (fac i j)) dp dq row col

/-- Countability of the scales supplies the two recurring classes,
even when the individual level sets have no regularity. -/
theorem one_scale_of_countable {U V : Figure} (hu : 0 < area U) (hv : 0 < area V)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (fac : ∀ i j, area (a i • U + b j • V) = (p i).eval (y j) * (q j).eval (x i))
    (dp : ∀ i, (p i).natDegree ≤ d) (dq : ∀ j, (q j).natDegree ≤ e)
    (mx : ¬ (range x).Countable) (my : ¬ (range y).Countable)
    (ca : (range a).Countable) (cb : (range b).Countable) :
    (∃ u, ∀ i, a i = u) ∨ ∃ v, ∀ j, b j = v := by
  obtain ⟨r,row⟩ := exists_recurs mx ca
  obtain ⟨s,col⟩ := exists_recurs my cb
  exact (one_scale_constant hu hv ha hb fac dp dq row col).imp
    (fun h => ⟨a r,h⟩) (fun h => ⟨b s,h⟩)

private theorem mixed_sq (H T : Figure) : area H * area T ≤ mixed H T ^ 2 := by
  have h := quermassintegralMixed_genMinkowski (by decide : 2 ≤ 2) le_rfl H T
  rw [Nat.sub_self,quermassintegralMixed_zero (by decide),
    quermassintegralMixed_zero (by decide)] at h
  change area H ^ 1 * area T ≤ mixed H T ^ 2 at h
  rwa [pow_one] at h

/-- Only one increment needs interior. The second may be a segment
as long as it strictly increases the area of the base. -/
theorem strict_area_cross_of_gain (H U V : Figure) (hu : 0 < area U)
    (gain : area H < area (H+V)) :
    area (H+U+V) * area H < area (H+U) * area (H+V) := by
  have hn : 0 ≤ area H := measureReal_nonneg
  have a : 0 ≤ mixed H U := mixedQuermassintegral_nonneg 0 H U
  have b : 0 ≤ mixed H V := mixedQuermassintegral_nonneg 0 H V
  have vn : 0 ≤ area V := measureReal_nonneg
  have inc : 0 < 2 * mixed H V + area V := by
    rw [area_sum] at gain
    linarith only [gain]
  have rev : area H * mixed U V ≤ 2 * mixed H U * mixed H V := by
    rcases hn.eq_or_lt with z|pos
    · rw [← z,zero_mul]
      exact mul_nonneg (mul_nonneg zero_le_two a) b
    have ap : 0 < mixed H U := lt_of_le_of_ne a (fun z => by
      have h := mixed_sq H U
      rw [← z,sq,zero_mul] at h
      exact (mul_pos pos hu).not_ge h)
    have bp : 0 < mixed H V := lt_of_le_of_ne b (fun z => by
      have h := mixed_sq H V
      rw [← z,sq,zero_mul] at h
      have vp : 0 < area V := by rw [← z, mul_zero, zero_add] at inc; exact inc
      exact (mul_pos pos vp).not_ge h)
    have m := mixed_sq H (mixed H V • U + mixed H U • V)
    rw [area_dilates U V b a,add_right,scale_right _ _ b,scale_right _ _ a] at m
    apply le_of_mul_le_mul_left _ (mul_pos (mul_pos zero_lt_two ap) bp)
    have h₁ := mul_nonneg hn (mul_nonneg hu.le (sq_nonneg (mixed H V)))
    have h₂ := mul_nonneg hn (mul_nonneg vn (sq_nonneg (mixed H U)))
    linarith only [m,h₁,h₂]
  rw [area_sum (H+U) V,add_left,area_sum H U,area_sum H V]
  linarith only [rev,mul_pos hu inc,mul_nonneg a vn]

private theorem area_add_increase (H V : Figure) (hv : 0 < area V) :
    area H < area (H+V) := by
  rw [area_sum]
  have b : 0 ≤ mixed H V := mixedQuermassintegral_nonneg 0 H V
  linarith only [b,hv]

theorem strict_area_cross (H U V : Figure) (hu : 0 < area U) (hv : 0 < area V) :
    area (H+U+V) * area H < area (H+U) * area (H+V) :=
  strict_area_cross_of_gain H U V hu (area_add_increase H V hv)

/-- At the two recurring reference shapes there cannot be a
positive-area Minkowski increment on both sides. The increments do
not have to repeat or be homothetic to either reference shape. -/
theorem no_two_increments {A : ι → Figure} {B : κ → Figure}
    (fac : ∀ i j, area (A i + B j) = (p i).eval (y j) * (q j).eval (x i))
    (dp : ∀ i, (p i).natDegree ≤ d)
    {r i : ι} {s j : κ} (row : Recurs x A r) (col : Recurs y B s)
    {U V : Figure} (hu : 0 < area U) (hv : 0 < area V)
    (a : A i = A r + U) (b : B j = B s + V) : False := by
  have tr : A i + B s = A r + B s + U := by rw [a,add_right_comm]
  have z : area (A i + B s) ≠ 0 := by
    rw [tr,area_sum]
    have m : 0 ≤ mixed (A r + B s) U := mixedQuermassintegral_nonneg 0 _ _
    exact (add_pos_of_nonneg_of_pos (add_nonneg measureReal_nonneg
      (mul_nonneg zero_le_two m)) hu).ne'
  have eq := cross_at (Z := fun C T => area (C+T)) fac dp row col j z
  rw [b,← add_assoc,tr,← add_assoc] at eq
  exact (strict_area_cross (A r+B s) U V hu hv).ne eq

/-- No opposite increment giving an area gain can coexist with
a full-dimensional increment on an opposite pair of rows, or from
a recurring row to any other row. No genericity is assumed. -/
theorem no_opposite_gain {A : ι → Figure} {B : κ → Figure}
    (fac : ∀ i j, area (A i + B j) = (p i).eval (y j) * (q j).eval (x i))
    {r i : ι} {s j : κ} (hx : x i = x r ∨ Recurs x A r) (hy : y j = y s)
    {U V : Figure} (a : A i = A r + U) (b : B j = B s + V)
    (hu : 0 < area U) (gain : area (A r+B s) < area (A r+B s+V)) : False := by
  have eq := same_slope (A := A) (B := B) (Z := fun C T => area (C+T)) fac hx hy
  rw [a,b,← add_assoc,add_right_comm (A r) U (B s),← add_assoc] at eq
  exact (strict_area_cross_of_gain (A r+B s) U V hu gain).ne eq

/-- At every slope assume the two representatives are identical or one
is the other plus a positive-area summand. On one side all pairs with
equal slope must then coincide. Different slopes can still vary. -/
theorem equal_on_one_side {A : ι → Figure} {B : κ → Figure}
    (fac : ∀ i j, area (A i + B j) = (p i).eval (y j) * (q j).eval (x i))
    (rows : ∀ i r, x i = x r → A i ≠ A r → ∃ U : Figure, 0 < area U ∧
      (A i = A r + U ∨ A r = A i + U))
    (cols : ∀ j s, y j = y s → B j ≠ B s → ∃ V : Figure, 0 < area V ∧
      (B j = B s + V ∨ B s = B j + V)) :
    (∀ i r, x i = x r → A i = A r) ∨ ∀ j s, y j = y s → B j = B s := by
  by_contra! h
  obtain ⟨⟨i,r,xi,ne⟩,⟨j,s,yj,df⟩⟩ := h
  obtain ⟨U,hu,inc⟩ := rows i r xi ne
  obtain ⟨V,hv,add⟩ := cols j s yj df
  have stop {k l : ι} {u v : κ} (a : x k = x l) (b : y u = y v)
      (c : A k = A l + U) (d : B u = B v + V) : False :=
    no_opposite_gain fac (Or.inl a) b c d hu (area_add_increase _ _ hv)
  rcases inc with a|a <;> rcases add with b|b
  · exact stop xi yj a b
  · exact stop xi yj.symm a b
  · exact stop xi.symm yj a b
  · exact stop xi.symm yj.symm a b

end Matheron.Mean
