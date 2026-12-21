import MiddleControl

/-! A five-dimensional section bound from an untilted chord bound
and four bounded transverse coordinates. The constant works for a
whole family of bodies with arbitrary widths and bounded tilts. -/
open Set MeasureTheory Real Filter
noncomputable section
namespace Matheron.Contact.Tangential

variable {q C T B W : ℝ}

/-- The same estimate controls a central slice at depth d and an end
cut at depth at most d, even when the new height is negative. -/
theorem inclined_chord (hq : q ∈ Ico (0:ℝ) 1) (hc : 0 ≤ C) (ht : 0 ≤ T) :
    ∃ D ≥ 0, ∀ {d r u : ℝ}, 1 ≤ d → 0 ≤ r → r ≤ d + T*|u| →
      |u| ≤ C * max 1 (r^q) → |u| ≤ D*d^q := by
  obtain ⟨S,hs,big⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((tendsto_rpow_atTop (sub_pos.mpr hq.2)).eventually (eventually_gt_atTop (2*T*C)))).exists
  have ps : 0 < S := by linarith
  refine ⟨C*S^q,by positivity,?_⟩
  intro d r u hd hr shift width
  have pd : 0 < d := by linarith
  have sd := le_mul_of_one_le_right ps.le hd
  have bound : r ≤ S*d := by
    by_contra! h
    have pr := ps.trans (sd.trans_lt h)
    have l := big.trans_le (rpow_le_rpow ps.le (sd.trans h.le) (sub_pos.mpr hq.2).le)
    rw [rpow_sub pr,rpow_one] at l
    have x := (lt_div_iff₀ (rpow_pos_of_pos pr q)).mp l
    rw [max_eq_right (one_le_rpow (by linarith : 1 ≤ r) hq.1)] at width
    linarith only [x,shift,h,mul_le_mul_of_nonneg_left width ht,
      mul_le_mul_of_nonneg_right hs pd.le]
  refine width.trans ?_
  rw [mul_assoc,← Real.mul_rpow ps.le pd.le]
  exact mul_le_mul_of_nonneg_left (max_le
    (one_le_rpow (by linarith) hq.1) (rpow_le_rpow hr bound hq.1)) hc

theorem section_box {S : Set Five} {A : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (u : ∀ y ∈ S, |y 0| ≤ A) (v : ∀ y ∈ S, ∀ i : Fin 4, |y i.succ| ≤ B) :
    volume.real S ≤ 2*A*(2*B)^4 := by
  let f : Fin 5 → ℝ := Fin.cons A (fun _ => B)
  have bd (y : Five) (hy : y ∈ S) (i : Fin 5) : |y i| ≤ f i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact u y hy
    · exact v y hy j
  have nn (i : Fin 5) : 0 ≤ f i := by
    exact Fin.cases ha (fun _ => hb) i
  have le : -f ≤ f := fun i => neg_le_self (nn i)
  have sub : S ⊆ WithLp.ofLp ⁻¹' Icc (-f) f := fun y hy =>
    ⟨fun i => (abs_le.mp (bd y hy i)).1,fun i => (abs_le.mp (bd y hy i)).2⟩
  have eq := (PiLp.volume_preserving_ofLp (Fin 5)).measure_preimage
    (measurableSet_Icc (a := -f) (b := f)).nullMeasurableSet
  refine (measureReal_mono sub (eq.trans_ne isCompact_Icc.measure_lt_top.ne)).trans ?_
  rw [measureReal_def,eq,Real.volume_Icc_pi_toReal le,Fin.prod_univ_succ]
  simp [f,two_mul]

private theorem depth_shift {t : ℝ} (ht : |t| ≤ T) (x u : ℝ) :
    depth W (x+t*u) ≤ depth W x + T*|u| := by
  have b := abs_le.mp ((abs_mul t u).le.trans
    (mul_le_mul_of_nonneg_right ht (abs_nonneg u)))
  unfold depth
  rcases le_total x (W-x) with h|h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (add_le_add_right b.2 _)
  rw [min_eq_right h]
  exact (min_le_right _ _).trans (by linarith only [b.1])

/-- The contact points need not be extrema of the inclined height. -/
theorem chart_of_chords (hq : q ∈ Ico (0:ℝ) 1) (hc : 0 ≤ C) (ht : 0 ≤ T)
    (hb : 0 ≤ B) :
    ∃ M ≥ 0, ∀ {A : SlabChart} {W t L : ℝ}, |t| ≤ T →
      IsCompact A.body → Convex ℝ A.body →
      (section5 A.body 0).Nonempty → (section5 A.body W).Nonempty →
      (∀ z ∈ A.body, ‖A.exponent z‖ ≤ L) →
      (∀ x y, (x,y) ∈ A.body →
        0 ≤ depth W (x+t*y 0) ∧ |y 0| ≤ C * max 1 ((depth W (x+t*y 0))^q)) →
      (∀ x y, (x,y) ∈ A.body → ∀ i : Fin 4, |y i.succ| ≤ B) →
      A.Valid W q M L := by
  obtain ⟨D,hd,chord⟩ := inclined_chord hq hc ht
  refine ⟨2*D*(2*B)^4,by positivity,?_⟩
  intro A W t L h k v n₀ n₁ bd u y
  refine ⟨k,v,?_,bd,?_⟩
  · obtain ⟨z,hz⟩ := n₀
    obtain ⟨w,hw⟩ := n₁
    have line := (v.linear_image (LinearMap.fst ℝ ℝ Five)).ordConnected
    intro x hx
    obtain ⟨⟨a,b⟩,hp,e⟩ := line.out (show (0:ℝ) ∈ _ from ⟨(0,z),hz,rfl⟩)
      (show W ∈ _ from ⟨(W,w),hw,rfl⟩) hx
    change a = x at e
    exact ⟨b,e ▸ hp⟩
  intro x hx
  have height : 0 < depth W x := zero_lt_one.trans_le hx
  have width (z : Five) (hz : z ∈ section5 A.body x) : |z 0| ≤ D * (depth W x)^q :=
    chord hx (u x z hz).1 (depth_shift h x (z 0)) (u x z hz).2
  exact (section_box (by positivity) hb width (y x)).trans (le_of_eq (by ring))

end Matheron.Contact.Tangential
