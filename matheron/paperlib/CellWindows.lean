import LevelMass
import AnchorBounds

/-! A common kernel estimate for a short cell and a whole long
group. The smoothing radii always use their own endpoint dates. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Matheron.Contact

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
  {loc : ℂ → X} {ε C : ℝ} {j : ℕ} {x y : ℂ} {t u g : ℝ}

def windowConstant (C ε : ℝ) := 30 + 2 * Real.log (1+C/ε) + 4*C

theorem windowConstant_pos (hc : 0 ≤ C) (he : 0 < ε) : 0 < windowConstant C ε := by
  have l := Real.log_nonneg (show 1 ≤ 1+C/ε by exact le_add_of_nonneg_right (by positivity))
  unfold windowConstant
  positivity

def nearPrice (K : ℝ) (j : ℕ) := ENNReal.ofReal (K*((j:ℝ)+1))
def farPrice (K : ℝ) (j : ℕ) := ENNReal.ofReal (K*Real.exp (-(j:ℝ)/5))

/-- The gap and the distance between the centres are the only
geometric costs. Taking a wider time interval than necessary avoids
a distinction between the two endpoints. -/
private theorem window_price {n V a b : ℝ}
    (hc : 0 ≤ C) (he : 0 < ε) (small : ε ≤ 1) (large : 2*C ≤ (j:ℝ)/5)
    (hg : 1/2 ≤ g) (ht : t ∈ Icc (n-V) (n+V)) (hu : u ∈ Icc (n-V) (n+V))
    (xy : dist x y ≤ C * Real.exp (-n + a))
    (sep : (j:ℝ)/5 ≤ b-a) (room : V+1 ≤ b) (hV : 2*V ≤ 8*g)
    (low : 0 ≤ a+V) (high : a+V ≤ 6*((j:ℝ)+1)*g)
    (near : ∀ w, dist x w < Real.exp (-n+b) →
      (x,Sum.inl w) ∈ NearLevel μ loc j) :
    WindowBounds ε (NearLevel μ loc j) (nearPrice (windowConstant C ε) j)
      (farPrice (windowConstant C ε) j) x y t u g := by
  have gp : 0 < g := by linarith
  have jp : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have l := Real.log_nonneg (show 1 ≤ 1+C/ε by exact le_add_of_nonneg_right (by positivity))
  have p := windowConstant_pos hc he
  refine WindowBounds.of_anchor (n := n) (V := V) (W := V) (H := 2*V) he gp hc low
    (abs_le.mpr ⟨by linarith [ht.1,hu.2],by linarith [ht.2,hu.1]⟩)
    (le_min ht.1 hu.1) (max_le ht.2 hu.2) xy ?_ ?_ near ?_ ?_
  · have two : 2 * ε ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    refine (mul_le_mul_of_nonneg_right two (Real.exp_pos V).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  · linarith [Real.add_one_le_exp (b-a)]
  · apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ gp]
    have k : 14 + 2*Real.log (1+C/ε) ≤ windowConstant C ε := by
      unfold windowConstant
      linarith
    have m : 0 ≤ ((j:ℝ)+1)*g := by positivity
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right k m)
    have h : 1/2 ≤ ((j:ℝ)+1)*g := by nlinarith
    linarith only [hV,high,hg,mul_nonneg jp gp.le,
      mul_le_mul_of_nonneg_left h l]
  · apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ gp]
    have k : 4*C ≤ windowConstant C ε := by unfold windowConstant; linarith
    have h := mul_le_mul_of_nonneg_left hg p.le
    have e := Real.exp_le_exp.mpr (show a-b ≤ -(j:ℝ)/5 by linarith)
    rw [mul_right_comm _ _ g]
    exact mul_le_mul (by linarith) e (Real.exp_pos _).le (by positivity)

def CellWindow (μ : Measure X) (loc : ℂ → X) (C : ℝ) (x y : ℂ) (j : ℕ) (t u g : ℝ) : Prop :=
  (∃ n : ℕ, ShortSite μ (loc x) n j ∧ 1/2 ≤ g ∧
    t ∈ Icc ((n:ℝ)-2) ((n:ℝ)+2) ∧ u ∈ Icc ((n:ℝ)-2) ((n:ℝ)+2) ∧
    dist x y ≤ C * Real.exp (-(n:ℝ) + 3*j/2)) ∨
  (∃ n d : ℕ, 1 ≤ d ∧ AtLevel μ (loc x) n d j ∧ (d:ℝ) ≤ g ∧
    t ∈ Icc ((n:ℝ)-4*d) ((n:ℝ)+4*d) ∧ u ∈ Icc ((n:ℝ)-4*d) ((n:ℝ)+4*d) ∧
    dist x y ≤ C * Real.exp (-(n:ℝ) + 2*d))

theorem CellWindow.price (h : CellWindow μ loc C x y j t u g)
    (hc : 0 ≤ C) (he : 0 < ε) (small : ε ≤ 1)
    (hj : 4 ≤ (j:ℝ)) (large : 2*C ≤ (j:ℝ)/5) :
    WindowBounds ε (NearLevel μ loc j) (nearPrice (windowConstant C ε) j)
      (farPrice (windowConstant C ε) j) x y t u g := by
  rcases h with ⟨n,short,gap,ht,hu,xy⟩ | ⟨n,d,hd,level,gap,ht,hu,xy⟩
  · refine window_price (b := 9*(j:ℝ)/5) hc he small large gap ht hu xy
      (by linarith) (by linarith) (by linarith) (by linarith) (by nlinarith) ?_
    exact fun w hw => ⟨w,rfl,Or.inl ⟨n,short,hw.le⟩⟩
  · have pd : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have low := level.1.2.1
    have q := Real.log_le_log (half_pos (Real.exp_pos _)) low
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp] at q
    have dj : (j:ℝ) ≤ d := by linarith [level.2.1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    refine window_price (b := 5*(d:ℝ)) hc he small large (by linarith) ht hu xy
      (by linarith) (by linarith) (by linarith) (by linarith) (by nlinarith) ?_
    exact fun w hw => ⟨w,rfl,Or.inr ⟨n,d,hd,level,hw.le⟩⟩

end Matheron.Contact
