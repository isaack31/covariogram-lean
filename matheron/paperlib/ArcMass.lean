import ArcContacts

/-! The length integral in the original coordinates before a shear.
This proves the chord estimate for that integral. Identifying it with
a given surface area measure is a separate change-of-variables step. -/
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Matheron.Contact

def arcWeight (q u : ℝ) := Real.sqrt ((1-q*u)^2+u^2)

def graphMass (D : Set (ℝ × ℝ)) (q s t : ℝ) :=
  (∫⁻ a in arcDomain D s t, ENNReal.ofReal (arcWeight q (graphSlope D a))).toReal

theorem arcWeight_bounds {q u : ℝ} (h : |u| ≤ 1) (k : |q*u| ≤ 1/2) :
    1/2 ≤ arcWeight q u ∧ arcWeight q u ≤ 2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  obtain ⟨kl,ku⟩ := abs_le.mp k
  constructor
  · exact Real.le_sqrt_of_sq_le (by
      nlinarith only [ku,sq_nonneg u,mul_nonneg (show 0 ≤ 1/2-q*u by linarith)
        (show 0 ≤ 3/2-q*u by linarith)])
  · refine Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩
    nlinarith only [mul_nonneg (show 0 ≤ 1-u by linarith) (show 0 ≤ 1+u by linarith),
      mul_nonneg (show 0 ≤ 1/2+q*u by linarith) (show 0 ≤ 5/2-q*u by linarith)]

theorem mass_from_supports {D : Set (ℝ × ℝ)} (k : IsCompact D) (cv : Convex ℝ D)
    {a b s t q : ℝ} (l : SupportsAt D a s) (r : SupportsAt D b t) (st : s < t)
    (left : ∀ u, SupportsAt D u s → u ≤ a) (right : ∀ u, SupportsAt D u t → b ≤ u)
    (small : max (-s) t ≤ 1) (shear : |q| * max (-s) t ≤ 1/2) :
    graphMass D q s t / 2 ≤ b-a ∧ b-a ≤ 2 * graphMass D q s t := by
  have ab : a ≤ b := le_of_not_gt fun h => st.not_ge (r.ordered l h)
  obtain ⟨sub,sup⟩ := arc_interval k cv l r left right
  have weight (u : ℝ) (hu : u ∈ arcDomain D s t) :
      1/2 ≤ arcWeight q (graphSlope D u) ∧ arcWeight q (graphSlope D u) ≤ 2 := by
    have le : |graphSlope D u| ≤ max (-s) t := abs_le.mpr
      ⟨by linarith [le_max_left (-s) t,hu.2.1],hu.2.2.le.trans (le_max_right _ _)⟩
    exact arcWeight_bounds (le.trans small) (by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left le (abs_nonneg _)).trans shear)
  let W := fun a => ENNReal.ofReal (arcWeight q (graphSlope D a))
  have lower := (setLIntegral_mono' (μ := volume) (f := fun _ => ENNReal.ofReal (1/2))
    (g := W) measurableSet_Ioo (fun u hu => ENNReal.ofReal_le_ofReal (weight u (sub hu)).1)).trans
      (lintegral_mono_set sub)
  have upper := (setLIntegral_mono (μ := volume) (s := arcDomain D s t)
    (f := W) (g := fun _ => ENNReal.ofReal 2) measurable_const
    (fun u hu => ENNReal.ofReal_le_ofReal (weight u hu).2)).trans (lintegral_mono_set sup)
  rw [setLIntegral_const,Real.volume_Ioo] at lower
  rw [setLIntegral_const,Real.volume_Icc] at upper
  have fin : ENNReal.ofReal 2 * ENNReal.ofReal (b-a) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have low := ENNReal.toReal_mono (ne_top_of_le_ne_top fin upper) lower
  have high := ENNReal.toReal_mono fin upper
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (sub_nonneg.mpr ab)] at low high
  change _ ≤ graphMass D q s t at low
  change graphMass D q s t ≤ _ at high
  constructor <;> linarith only [low,high]

theorem cap_from_graph {D : Set (ℝ × ℝ)} (k : IsCompact D) (cv : Convex ℝ D)
    {H h r U L x y t s q : ℝ} (top : (0,0) ∈ D) (ctr : (0,H) ∈ D)
    (ph : 0 < h) (pr : 0 < r) (deep : 2*h ≤ H) (above : ∀ p ∈ D, 0 ≤ p.2)
    (ht : r/2 ≤ t) (ht' : t ≤ 4*r) (hs : r/2 ≤ s) (hs' : s ≤ 4*r)
    (l : SupportsAt D (-y) (-s)) (u : SupportsAt D x t)
    (left : ∀ a, SupportsAt D a (-s) → a ≤ -y) (right : ∀ a, SupportsAt D a t → x ≤ a)
    (small : max s t ≤ 1) (shear : |q| * max s t ≤ 1/2)
    (hi : (U,h) ∈ D) (lo : (-L,h) ∈ D)
    (ends : ∀ w, (w,h) ∈ D → -L ≤ w ∧ w ≤ U) :
    (1/8)*min (graphMass D q (-s) t) (h/r) ≤ U+L ∧
      U+L ≤ 4*(graphMass D q (-s) t+h/r) := by
  have est := mass_from_supports k cv l u (by linarith) left right
    (by simpa using small) (q := q) (by simpa using shear)
  rw [sub_neg_eq_add] at est
  obtain ⟨d,rp,maxR⟩ := u
  obtain ⟨e,lp,maxL⟩ := l
  exact cap_from_contacts cv top ctr ph pr deep above rp lp ht ht' hs hs' maxR
    (fun p hp => by simpa only [neg_mul,mul_neg,neg_neg] using maxL p hp) hi lo ends est.1 est.2

end Matheron.Contact
