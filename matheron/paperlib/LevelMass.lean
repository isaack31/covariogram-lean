import AngularGroup
import AngularCount
import OpenSections

/-! The two near-pole estimates in the same chart. All estimates
hold in outer measure, before any choice of anchors or dates. -/
open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace Matheron.Contact

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
  {σ : Measure ℂ} {c : ℝ} {loc : ℂ → X}

/-- The slope measure is dominated by the image of the angular
measure restricted to the chart, including on arbitrary subsets. -/
structure SlopeMeasure (μ : Measure X) (σ : Measure ℂ) (loc : ℂ → X) (c : ℝ) where
  F : Set X
  x : X → ℝ
  pos : 0 ≤ c
  inv : ∀ u ∈ F, loc (x u) = u
  dist_le : ∀ u ∈ F, ∀ w : ℂ, dist u (loc w) ≤ |x u - w.re|
  bound : ∀ A : Set ℂ, σ A ≤ ENNReal.ofReal c * μ {u | u ∈ F ∧ (x u : ℂ) ∈ A}

variable [IsFiniteMeasure μ]

theorem RadiusTrack.short_mass {x : X} (T : RadiusTrack μ x) (n j : ℝ)
    (hj : j ≤ T.index (n+1/2)) :
    μ (ball x (Real.exp (-n+j-1/2))) ≤ ENNReal.ofReal (Real.exp (-j)) := by
  let s := n+1/2
  have m : T.l s ≤ Real.exp (-j) := by
    rw [← Real.exp_log (T.mass s), Real.exp_le_exp]
    change j ≤ -Real.log (T.l s) at hj
    linarith
  have h : Real.exp (-n+j-1/2) ≤ T.r s := by
    apply le_of_mul_le_mul_right _ (T.mass s)
    rw [T.scale]
    refine (mul_le_mul_of_nonneg_left m (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold s
    linarith
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal
    ((measureReal_mono (ball_subset_ball h)).trans ((T.lower s).trans m))

def ShortSite (μ : Measure X) (u : X) (n j : ℕ) : Prop :=
  μ (ball u (Real.exp (-(n:ℝ)+j-1/2))) ≤ ENNReal.ofReal (Real.exp (-(j:ℝ))) ∧
  ¬ LongCell μ u n j

def NearLevel (μ : Measure X) (loc : ℂ → X) (j : ℕ) : Set (ℂ × (ℂ ⊕ Unit)) :=
  {p | ∃ w : ℂ, p.2 = Sum.inl w ∧
    ((∃ n : ℕ, ShortSite μ (loc p.1) n j ∧ dist p.1 w ≤ Real.exp (-(n:ℝ) + 9*j/5)) ∨
     (∃ n d : ℕ, 1 ≤ d ∧ AtLevel μ (loc p.1) n d j ∧ dist p.1 w ≤ Real.exp (-(n:ℝ) + 5*d)))}

def shortConstant (M : ℝ) :=
  1 + (230 + 800*(Real.log M + Real.log 2)) * (2 * Real.exp (1/2) + 1)

theorem shortConstant_pos {M : ℝ} (hm : 1 ≤ M) : 0 < shortConstant M := by
  have := Real.log_nonneg hm
  have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  unfold shortConstant
  positivity

theorem SlopeMeasure.near_bound (S : SlopeMeasure μ σ loc c) {M : ℝ}
    (hm : 1 ≤ M) (h0 : μ.real univ ≤ M) {j : ℕ} (hj : 1 ≤ j) (p : ℂ ⊕ Unit) :
    σ {z | (z,p) ∈ NearLevel μ loc j} ≤
      ENNReal.ofReal (c * (shortConstant M + 1) * ((j:ℝ)+1)^2 * Real.exp (-(j:ℝ)/5)) := by
  rcases p with w|p
  case inr =>
    have none : {z | (z,Sum.inr p) ∈ NearLevel μ loc j} = ∅ := by
      ext z
      simp [NearLevel]
    rw [none,measure_empty]
    exact zero_le
  let A (n : ℕ) := {u | u ∈ S.F ∧ ShortSite μ u n j ∧
    dist (S.x u : ℂ) w ≤ Real.exp (-(n:ℝ) + 9*j/5)}
  let B := {u | u ∈ S.F ∧ ∃ n d : ℕ, 1 ≤ d ∧ AtLevel μ u n d j ∧
    dist (S.x u : ℂ) w ≤ Real.exp (-(n:ℝ) + 5*d)}
  have close (u : X) : |S.x u - w.re| ≤ dist (S.x u : ℂ) w := by
    simpa only [dist_eq_norm,Complex.sub_re,Complex.ofReal_re] using
      Complex.abs_re_le_norm ((S.x u : ℂ) - w)
  have short : μ (⋃ n, A n) ≤ ENNReal.ofReal
      (shortConstant M * ((j:ℝ)+1)^2 * Real.exp (-(j:ℝ)/5)) := by
    apply short_cells μ A S.x w.re (loc w) j hj hm h0
    · intro n u hu v hv
      simpa only [S.inv v hv.1,Complex.ofReal_re] using S.dist_le u hu.1 (S.x v)
    · exact fun _ u hu => S.dist_le u hu.1 w
    · exact fun _ u hu => (close u).trans hu.2.2
    · exact fun _ _ hu => hu.2.1.1
    · exact fun _ _ hu => hu.2.1.2
  have long : μ B ≤ ENNReal.ofReal (Real.exp (-(j:ℝ))) := by
    apply long_cells μ (loc w) j
    rintro u ⟨hu,n,d,hd,level,near⟩
    exact ⟨n,d,hd,level,(S.dist_le u hu w).trans ((close u).trans near)⟩
  have sub : {u | u ∈ S.F ∧ ((S.x u : ℂ),Sum.inl w) ∈ NearLevel μ loc j} ⊆
      (⋃ n, A n) ∪ B := by
    rintro u ⟨hu,y,eq,h⟩
    change Sum.inl (β := Unit) w = Sum.inl y at eq
    obtain rfl := Sum.inl.inj eq
    simp only [S.inv u hu] at h
    rcases h with ⟨n,hs,near⟩ | long
    · exact Or.inl (mem_iUnion.mpr ⟨n,hu,hs,near⟩)
    · exact Or.inr ⟨hu,long⟩
  refine (S.bound _).trans ((mul_le_mul_of_nonneg_left
    ((measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add short long))) (zero_le)).trans ?_)
  have pos := shortConstant_pos hm
  have cp := S.pos
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul cp]
  apply ENNReal.ofReal_le_ofReal
  have le : Real.exp (-(j:ℝ)) ≤ ((j:ℝ)+1)^2 * Real.exp (-(j:ℝ)/5) :=
    (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j] :
      -(j:ℝ) ≤ -(j:ℝ)/5)).trans (le_mul_of_one_le_left (Real.exp_pos _).le
        (by nlinarith [Nat.cast_nonneg (α := ℝ) j]))
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl le) cp).trans (le_of_eq (by ring))

end Matheron.Contact
