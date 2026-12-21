import CapSupport

/-! Division of real Laplace transforms transfers equality of two caps.
We keep the arbitrarily small loss in the lower bound until the last step. -/

open MeasureTheory Set Filter Metric FormalMultilinearSeries
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron.SignedCaps
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {A B C D F : Set E} {u v w x : E} {h : ℝ}

variable [MeasurableSpace E] [BorelSpace E]

private theorem upper (a : Body A) {S : Set E} (sub : S ⊆ A) (ms : MeasurableSet S)
    (bd : ∀ x ∈ S, ⟪u,x⟫ ≤ h) (v : E) {t : ℝ} (pt : 0 ≤ t) :
    (∫ x in S, weight (t • u + v) x) ≤ Real.exp (t*h) * laplace A v := by
  have int (w : E) : IntegrableOn (weight w) A :=
    (show Continuous (weight w) by unfold weight; fun_prop).continuousOn.integrableOn_compact a.compact
  have le : (∫ x in S, weight v x) ≤ laplace A v :=
    setIntegral_mono_set (int v) (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall sub)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le (Real.exp_pos _).le)
  rw [← integral_const_mul]
  refine setIntegral_mono_on ((int _).mono_set sub)
    (((int _).mono_set sub).const_mul _) ms fun x hx => ?_
  rw [weight,weight,← Real.exp_add,Real.exp_le_exp,inner_add_left,real_inner_smul_left]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (bd x hx) pt) _

private theorem signed_upper (a : Body A) (c : Body C) (bd : Bound A C u h)
    (v : E) {t : ℝ} (pt : 0 ≤ t) :
    |laplace A (t • u + v) - laplace C (t • u + v)| ≤
      Real.exp (t*h) * (laplace A v + laplace C v) := by
  let w := t • u + v
  have ct : Continuous (weight w) := by unfold weight; fun_prop
  have ma := a.compact.measurableSet
  have mc := c.compact.measurableSet
  have pos (S : Set E) : 0 ≤ ∫ x in S, weight w x :=
    integral_nonneg (fun _ => (Real.exp_pos _).le)
  have ua := upper a (show A \ C ⊆ A from sdiff_subset) (ma.diff mc)
    (fun x hx => bd.1 x hx.1 hx.2) v pt
  have uc := upper c (show C \ A ⊆ C from sdiff_subset) (mc.diff ma)
    (fun x hx => bd.2 x hx.1 hx.2) v pt
  have eq : laplace A w - laplace C w =
      (∫ x in A \ C, weight w x) - ∫ x in C \ A, weight w x := by
    have e₁ : A \ C = A \ (A ∩ C) := by grind
    have e₂ : C \ A = C \ (A ∩ C) := by grind
    rw [e₁,e₂,setIntegral_sdiff (ma.inter mc) (ct.continuousOn.integrableOn_compact a.compact)
      inter_subset_left,setIntegral_sdiff (ma.inter mc) (ct.continuousOn.integrableOn_compact c.compact)
      inter_subset_right, sub_sub_sub_cancel_right]
    rfl
  change |laplace A w - laplace C w| ≤ _
  rw [eq,mul_add]
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg (pos _),abs_of_nonneg (pos _)]; exact add_le_add ua uc)

private theorem tilted_lower (c : Body C) (v w : E) :
    laplace C w ≤ Real.exp (H C (-v)) * laplace C (w+v) := by
  have int (u : E) : IntegrableOn (weight u) C :=
    (show Continuous (weight u) by unfold weight; fun_prop).continuousOn.integrableOn_compact c.compact
  rw [laplace,laplace,← integral_const_mul]
  refine setIntegral_mono_on (int _) ((int _).const_mul _) c.compact.measurableSet fun x hx => ?_
  have le := leH c (-v) hx
  rw [inner_neg_left] at le
  simp only [← Real.exp_add,Real.exp_le_exp,inner_add_left]
  linarith

private theorem moment_eq (S : Set E) (u v : E) (d : ℝ) (n : ℕ) :
    moment S (level u d) (weight v) n =
      Real.exp (-n * d) * laplace S ((n : ℝ) • u + v) := by
  rw [moment,laplace,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [weight,level,← Real.exp_nat_mul,← Real.exp_add,inner_add_left,real_inner_smul_left]
  congr 1
  ring

private theorem decay (a : Body A) (b : Body B) (c : Body C)
    (prod : ∀ w, laplace A w * laplace B w = laplace C w * laplace D w)
    (bd : Bound A C u h) {r : ℝ} (gt : h + H B u - H C u < r) (v : E) :
    Summable (fun n => moment B (level u r) (weight v) n -
      moment D (level u r) (weight v) n) := by
  obtain ⟨s,ls,hs⟩ := exists_between (show h + H B u - r < H C u by linarith)
  obtain ⟨k,pk,low⟩ := c.laplace_lower u s hs
  let L := Real.exp (H C (-v)) * (laplace A v + laplace C v) * laplace B v
  have sm := summable_geometric_of_lt_one (Real.exp_pos (h + H B u - s - r)).le
    (Real.exp_lt_one_iff.mpr (by linarith only [ls]))
  refine Summable.of_norm_bounded (sm.mul_left (L/k)) fun n => ?_
  let t : ℝ := n
  let w := t • u + v
  have pt : 0 ≤ t := Nat.cast_nonneg _
  have lt := (low t pt).trans (tilted_lower c v (t • u))
  have bt : laplace B w ≤ Real.exp (t*H B u) * laplace B v :=
    upper b (Subset.refl B) b.compact.measurableSet (fun _ hx => leH b u hx) v pt
  have diff : |laplace B w - laplace D w| * laplace C w =
      |laplace A w - laplace C w| * laplace B w := by
    have eq : (laplace B w - laplace D w) * laplace C w =
        -(laplace A w - laplace C w) * laplace B w := by linarith only [prod w]
    have e := congrArg abs eq
    simpa only [abs_mul,abs_neg,abs_of_pos (b.laplace_pos w),abs_of_pos (c.laplace_pos w)] using e
  have up : |laplace B w - laplace D w| * (k * Real.exp (t*s)) ≤
      Real.exp (H C (-v)) * (Real.exp (t*h) * (laplace A v + laplace C v) *
        (Real.exp (t*H B u) * laplace B v)) := by
    refine le_trans (mul_le_mul_of_nonneg_left lt (abs_nonneg _)) ?_
    change _ * (_ * laplace C w) ≤ _
    rw [mul_left_comm,diff]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (signed_upper a c bd v pt) bt
      (b.laplace_pos _).le ((abs_nonneg _).trans (signed_upper a c bd v pt))) (Real.exp_pos _).le
  rw [Real.norm_eq_abs,moment_eq,moment_eq,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _),
    ← Real.exp_nat_mul]
  change Real.exp (-t*r) * |laplace B w - laplace D w| ≤
    L/k * Real.exp (t*(h+H B u-s-r))
  apply le_of_mul_le_mul_right _ (mul_pos pk (Real.exp_pos (t*s)))
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left up (Real.exp_pos _).le).trans_eq ?_
  unfold L
  rw [show t*(h+H B u-s-r) = -t*r + t*h + t*H B u - t*s by ring,
      Real.exp_sub,Real.exp_add,Real.exp_add]
  field_simp

/-- Equality of caps transfers to the other pair with the exact shift. -/
theorem transfer (a : Body A) (b : Body B) (c : Body C) (d : Body D)
    (prod : ∀ w, laplace A w * laplace B w = laplace C w * laplace D w)
    (bd : Bound A C u h) : Bound B D u (h + H B u - H C u) := by
  have aux (r : ℝ) (gt : h + H B u - H C u < r) : Bound B D u r := by
    have sm := decay a b c prod bd gt
    refine ⟨fun _ => recover b d u r sm,fun _ => recover d b u r (fun v => ?_)⟩
    simpa only [neg_sub] using (sm v).neg
  constructor
  · intro x hx ex
    by_contra! h
    obtain ⟨r,l,g⟩ := exists_between h
    exact g.not_ge ((aux r l).1 _ hx ex)
  · intro x hx ex
    by_contra! h
    obtain ⟨r,l,g⟩ := exists_between h
    exact g.not_ge ((aux r l).2 _ hx ex)

end Matheron.SignedCaps
