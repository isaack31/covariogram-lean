import AngularGroup
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-! Selection of a single centre for the lower bound at every multiplier.
A dyadic cover in a one-dimensional chart gives a quadratic denominator. -/
open MeasureTheory Set Metric
open scoped ENNReal
namespace Matheron.Contact
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private theorem dyadic_mass {M : ℝ} (hm : 0 < M) :
    (∑' n : ℕ, ENNReal.ofReal ((5*M/32)*((1/2:ℝ)^n))) = ENNReal.ofReal (5*M/16) := by
  have g := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h := g.mul_left (5*M/32)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable,h.tsum_eq]
  congr 1
  ring

/-- A single point of A works for the entire continuum of radii.
The chart is required only on A, not on all the balls. -/
theorem lower_anchor (μ : Measure X) {A : Set X} (x : X → ℝ) (w : ℝ)
    {R M : ℝ} (hr : 0 < R) (hm : 0 < M) (mass : ENNReal.ofReal (M/2) ≤ μ A)
    (chart : ∀ u ∈ A, ∀ v ∈ A, dist u v ≤ |x u - x v|)
    (close : ∀ u ∈ A, |x u - w| ≤ R) :
    ∃ y ∈ A, ∀ U : ℝ, 1 ≤ U → ENNReal.ofReal (M/(32*U^2)) ≤ μ (ball y (R/U)) := by
  let E (n : ℕ) := {y ∈ A | μ (ball y (R/(2*2^n))) < ENNReal.ofReal (M/(32*(2^n)^2))}
  have cost (n : ℕ) : μ (E n) ≤ ENNReal.ofReal ((5*M/32)*((1/2:ℝ)^n)) := by
    have le := chart_mass μ (E n) x w (r := R/(2*2^n)) (by positivity)
      (b := ENNReal.ofReal (M/(32*(2^n)^2)))
      (fun u hu v hv => chart u hu.1 v hv.1) (fun u hu => close u hu.1)
      (fun _ h => h.2.le)
    refine le.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have big : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    calc
      _ ≤ (5*2^n) * (M/(32*(2^n)^2)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [show 2*R/(R/(2*2^n)) = 4*2^n by field_simp; ring]
        linarith only [big]
      _ = _ := by rw [div_pow,one_pow]; field_simp
  have small : μ (⋃ n, E n) < μ A := by
    refine lt_of_le_of_lt ((measure_iUnion_le E).trans (tsum_le_tsum cost)) ?_
    rw [dyadic_mass hm]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith) |>.trans_le mass
  obtain ⟨y,hy,out⟩ := Set.not_subset.mp (fun h => small.not_ge (measure_mono h))
  refine ⟨y,hy,?_⟩
  intro U hu
  obtain ⟨n,l,h⟩ := exists_nat_pow_near hu (by norm_num : (1:ℝ) < 2)
  rw [pow_succ'] at h
  have ok : ENNReal.ofReal (M/(32*(2^n)^2)) ≤ μ (ball y (R/(2*2^n))) :=
    le_of_not_gt fun bad => out (mem_iUnion.mpr ⟨n,hy,bad⟩)
  refine le_trans ?_ (ok.trans (measure_mono (ball_subset_ball ?_)))
  · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hm.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l 2) (by norm_num)))
  · exact div_le_div_of_nonneg_left hr.le (by linarith) h.le

private theorem central_anchor (μ : Measure X) [IsFiniteMeasure μ] {F : Set X}
    (x : X → ℝ) (chart : ∀ u ∈ F, ∀ v ∈ F,
      dist u v ≤ |x u - x v| ∧ |x u - x v| ≤ 2 * dist u v)
    {z : X} {M r R : ℝ} (hm : 0 < M) (pr : 0 < r) (rr : 4*r ≤ R)
    (mass : M/2 ≤ μ.real (F ∩ ball z r)) :
    ∃ y ∈ F ∩ ball z r, ∀ U : ℝ, 1 ≤ U → M/(32*U^2) ≤ μ.real (ball y (R/U)) := by
  obtain ⟨y₀,hy₀⟩ := nonempty_of_measureReal_ne_zero ((half_pos hm).trans_le mass).ne'
  have close : ∀ u ∈ F ∩ ball z r, |x u - x y₀| ≤ R := by
    intro u hu
    refine (chart u hu.1 y₀ hy₀.1).2.trans ?_
    have h := dist_triangle u z y₀
    rw [dist_comm z y₀] at h
    linarith only [h,mem_ball.mp hu.2,mem_ball.mp hy₀.2,rr]
  have ma : ENNReal.ofReal (M/2) ≤ μ (F ∩ ball z r) :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr mass
  obtain ⟨y,hy,h⟩ := lower_anchor μ x (x y₀) (R := R) (by linarith) hm ma
    (fun u hu v hv => (chart u hu.1 v hv.1).1) close
  exact ⟨y,hy,fun U hU => (ENNReal.ofReal_le_iff_le_toReal
    (measure_ne_top μ _)).mp (h U hU)⟩

private theorem anchor_radii {n d M : ℝ} (hd : 4 ≤ d) (mass : Real.exp (-d/4)/2 ≤ M)
    (small : M ≤ 1) : 4 * Real.exp (-n-8*d) ≤ Real.exp (-n-4*d)/M ∧
    2 * Real.exp (-n+2*d) ≤ Real.exp (-n+10*d)/2 ∧
    Real.exp (5*d) * (2 * Real.exp (-n+4*d)/M) ≤ Real.exp (-n+10*d)/2 ∧
    Real.exp (4*d) ≤ Real.exp (5*d) * (M/2) := by
  have hm : 0 < M := lt_of_lt_of_le (half_pos (Real.exp_pos _)) mass
  have step (a : ℝ) : 2 * Real.exp a ≤ Real.exp (a+1) := by
    rw [Real.exp_add,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
  have grow (a b : ℝ) (ab : a + 3 ≤ b) : 8 * Real.exp a ≤ Real.exp b := by
    have h := Real.exp_le_exp.mpr (show a+1+1+1 ≤ b by linarith)
    linarith only [step a,step (a+1),step (a+1+1),h]
  have scaled (a b : ℝ) (ab : a+3 ≤ b + -d/4) : 4 * Real.exp a ≤ Real.exp b * M := by
    have h := mul_le_mul_of_nonneg_left mass (Real.exp_pos b).le
    rw [← mul_div_assoc,← Real.exp_add] at h
    linarith only [h,grow a _ ab]
  refine ⟨?_,?_,?_,?_⟩
  · rw [le_div_iff₀ hm]
    linarith only [grow (-n-8*d) (-n-4*d) (by linarith),Real.exp_pos (-n-8*d),
      mul_le_mul_of_nonneg_left small (Real.exp_pos (-n-8*d)).le]
  · linarith only [grow (-n+2*d) (-n+10*d) (by linarith),Real.exp_pos (-n+2*d)]
  · rw [← mul_div_assoc,div_le_iff₀ hm,← mul_assoc,mul_comm (Real.exp (5*d)) 2,
      mul_assoc,← Real.exp_add]
    linarith only [scaled (5*d+(-n+4*d)) (-n+10*d) (by linarith)]
  · linarith only [scaled (4*d) (5*d) (by linarith),Real.exp_pos (4*d)]

/-- The selected centre works for all times in the long comparison
window and all threshold radii satisfying the two ball inequalities.
The measure is the original angular measure. -/
theorem long_anchor (μ : Measure X) [IsFiniteMeasure μ] {F : Set X} (x : X → ℝ)
    (chart : ∀ u ∈ F, ∀ v ∈ F, dist u v ≤ |x u - x v| ∧ |x u - x v| ≤ 2 * dist u v)
    {p : X} (hp : p ∈ F) {n d j : ℕ} (hd : 4 ≤ d) (cell : AtLevel μ p n d j)
    (finite : μ.real univ ≤ Real.exp (4*(d:ℝ)))
    (loss : μ.real (ball p (Real.exp (-(n:ℝ)+10*d)) \ F) ≤ outerMass μ p n d / 4) :
    ∃ y ∈ F, |x p - x y| ≤ 4 * Real.exp (-(n:ℝ)+2*d) ∧
      ∀ t r l : ℝ, |t - n| ≤ 4*d → 0 < r → r*l = Real.exp (-t) →
      μ.real (ball y r) ≤ l → l ≤ μ.real (closedBall y r) →
      ∀ U : ℝ, 2 ≤ U →
        μ.real (ball y (U*r)) ≤ U*l ∧ l/(32*U^2) ≤ μ.real (ball y (r/U)) := by
  let M := outerMass μ p n d
  let R := Real.exp (-(n:ℝ)+10*d)
  let a := Real.exp (-(n:ℝ)-8*d)
  let b := Real.exp (-(n:ℝ)+2*d)
  let L := Real.exp (-(n:ℝ)-4*d)/M
  let H := 2 * Real.exp (-(n:ℝ)+4*d)/M
  let D := Real.exp (5*(d:ℝ))
  obtain ⟨⟨_,big,z,near,heavy⟩,level,_⟩ := cell
  have hm : 0 < M := (half_pos (Real.exp_pos _)).trans_le big
  have one : M ≤ 1 := by
    have le : Real.log M ≤ 0 := by
      change (j:ℝ) ≤ -Real.log M at level
      linarith [Nat.cast_nonneg (α := ℝ) j]
    simpa [Real.exp_log hm] using Real.exp_le_exp.mpr le
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨width,sep,room,tot⟩ := anchor_radii (n := n) hd' big one
  change 4*a ≤ L at width
  change 2*b ≤ R/2 at sep
  change D*H ≤ R/2 at room
  change Real.exp (4*(d:ℝ)) ≤ D*(M/2) at tot
  have ab : a ≤ b := Real.exp_le_exp.mpr (by linarith)
  have pa : 0 < a := Real.exp_pos _
  have close (y) (hy : y ∈ ball z a) : dist p y < 2*b := by
    linarith only [dist_triangle p z y,dist_comm z y,mem_ball.mp hy,ab,
      show dist p z ≤ b from near]
  have mass : M/2 ≤ μ.real (F ∩ ball z a) := by
    have sub : ball z a ⊆ (F ∩ ball z a) ∪ (ball p R \ F) := by
      intro y hy
      by_cases good : y ∈ F
      · exact Or.inl ⟨good,hy⟩
      · exact Or.inr ⟨mem_ball.mpr (by linarith [close y hy,dist_comm p y]),good⟩
    have bound := (measureReal_mono (μ := μ) sub).trans (measureReal_union_le _ _)
    change 9/10*M < μ.real (ball z a) at heavy
    change μ.real (ball p R \ F) ≤ M/4 at loss
    linarith only [bound,heavy,loss,hm]
  obtain ⟨y,⟨fy,hy⟩,low⟩ := central_anchor μ x chart hm pa width mass
  have py := close y hy
  refine ⟨y,fy,(chart _ hp _ fy).2.trans (by change _ ≤ 4*b; linarith),?_⟩
  have ph : 0 < H := by unfold H; positivity
  have oneD : 1 ≤ D := Real.one_le_exp_iff.mpr (by linarith)
  have LH : L ≤ H := div_le_div_of_nonneg_right
    ((Real.exp_le_exp.mpr (show -(n:ℝ)-4*d ≤ -(n:ℝ)+4*d by linarith)).trans
      (by linarith [Real.exp_pos (-(n:ℝ)+4*d)])) hm.le
  have outer (r : ℝ) (hr : r ≤ R/2) : μ.real (closedBall y r) ≤ M := by
    change _ ≤ μ.real (ball p R)
    refine measureReal_mono ?_
    intro u hu
    apply mem_ball.mpr
    linarith only [dist_triangle u y p,dist_comm p y,mem_closedBall.mp hu,py,sep,hr]
  have fit : H ≤ R/2 := (le_mul_of_one_le_left ph.le oneD).trans room
  intro t r l ht pr eq left right
  have lo : Real.exp (-(n:ℝ)-4*d) ≤ r*l := by
    rw [eq]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp ht).2])
  have hi : r*l ≤ Real.exp (-(n:ℝ)+4*d) := by
    rw [eq]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp ht).1])
  have lr : L ≤ r := by
    by_contra! h
    have lM := right.trans (outer r (h.le.trans (LH.trans fit)))
    exact h.not_ge ((div_le_iff₀ hm).mpr
      (lo.trans (mul_le_mul_of_nonneg_left lM pr.le)))
  have ml : M/2 ≤ l := by
    refine mass.trans ((measureReal_mono ?_).trans left)
    rintro u ⟨_,hu⟩
    apply mem_ball.mpr
    linarith only [mem_ball.mp hu,mem_ball.mp hy,dist_triangle u z y,dist_comm z y,pa,width,lr]
  have rh : r ≤ H := (le_div_iff₀ hm).mpr (by
    linarith only [hi,mul_le_mul_of_nonneg_left ml pr.le])
  have lM := right.trans (outer r (rh.trans fit))
  intro U hu
  have pu : 0 < U := by linarith
  constructor
  · rcases le_total U D with le|le
    · have h := (mul_le_mul le rh pr.le (Real.exp_pos _).le).trans room
      have up := (measureReal_mono (μ := μ)
        (show ball y (U*r) ⊆ closedBall y (U*r) from ball_subset_closedBall)).trans (outer _ h)
      refine up.trans ?_
      linarith only [ml,mul_le_mul_of_nonneg_right hu ((half_pos hm).le.trans ml)]
    · exact (measureReal_mono (subset_univ _)).trans ((finite.trans tot).trans
        (mul_le_mul le ml (half_pos hm).le pu.le))
  · exact (div_le_div_of_nonneg_right lM (by positivity)).trans
      ((low U (by linarith)).trans (measureReal_mono
        (ball_subset_ball (div_le_div_of_nonneg_right lr pu.le))))

end Matheron.Contact
