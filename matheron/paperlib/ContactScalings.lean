import GoodSides
import UniformLevels
import PairedChords
import ScaleNormalization

/-! Compactness at a fixed normal. The two charts and the ratio of
supports are specified before the frequency sequence is thinned. -/
open Set Filter MeasureTheory Metric Matheron.Surface
open scoped Topology
noncomputable section
namespace Matheron.Contact
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {D : Set Plane} {n : Plane} {δ M a : ℝ} {h l : ℕ → ℝ}

structure ThinScales (h l : ℕ → ℝ) : Prop where
  height : ∀ j, 0 < h j
  width : ∀ j, 0 < l j
  small : Tendsto h atTop (𝓝 0)
  narrow : Tendsto l atTop (𝓝 0)
  ratio : Tendsto (fun j => h j/l j) atTop (𝓝 0)

theorem ThinScales.mul (sc : ThinScales h l) (pa : 0 < a) :
    ThinScales (fun j => a*h j) (fun j => a*l j) := by
  refine ⟨fun j => mul_pos pa (sc.height j),fun j => mul_pos pa (sc.width j),
    by simpa using sc.small.const_mul a,by simpa using sc.narrow.const_mul a,?_⟩
  exact sc.ratio.congr fun j => (mul_div_mul_left _ _ pa.ne').symm

structure ChordPair (A : SideChart D n δ M) (B : SideChart D (-n) δ M)
    (a : ℝ) (h l : ℕ → ℝ) (d : ChordSides) : Prop where
  scales : ThinScales h l
  first : A.Converges h l d
  second : B.Converges (fun j => a*h j) (fun j => a*l j) d

private theorem narrow_of_atomless {μ : Measure Plane} [IsFiniteMeasure μ]
    (atom : μ {n} = 0) {r : ℕ → ℝ} (shrink : Tendsto r atTop (𝓝 0))
    (pl : ∀ j, 0 < l j) (mass : ∀ j, l j ≤ μ.real (closedBall n (r j))) :
    Tendsto l atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨η,pe,sm⟩ := uniform_small_balls μ (isCompact_singleton (x := n))
    (by simpa using atom) pos
  filter_upwards [shrink.eventually (gt_mem_nhds pe)] with j hj
  rw [Real.dist_eq,sub_zero,abs_of_pos (pl j)]
  exact lt_of_le_of_lt ((mass j).trans (measureReal_mono (closedBall_subset_closedBall hj.le)))
    (sm n (mem_singleton _))

/-- A bound for the actual chords at every positive depth. -/
def ChordBound (D : Set Plane) (n : Plane) (h l : ℕ → ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ j, ∀ u > (0:ℝ), rescaledChord D n (h j) (l j) u ≤ chordEnvelope C u

/-- The good scales need only occur on a tail. Both limits use the
same subsequence and the same profile at every positive depth. -/
theorem paired_profile (hD : Body D) {U R b c : ℝ}
    (pU : 0 < U) (hR : 2 ≤ R) (pb : 0 < b) (pc : 0 < c)
    (gap : 4*(1+c) < R*((1/8)*min (1/U) b))
    (hn : ‖n‖ = 1) (atom : surface (body hD) {n} = 0)
    {A : SideChart D n δ M} {B : SideChart D (-n) δ M} (pd : 0 < δ)
    (shear : A.chart.q = B.chart.q) (flip : B.chart.e 0 = -A.chart.e 0)
    (ra : RegularPole D A.chart.p n) (rb : RegularPole D B.chart.p (-n))
    (pa : 0 < a) (comp : SupportRatio D A.chart.p B.chart.p n a)
    {s : ℕ → ℝ} (big : Tendsto s atTop atTop)
    (good : ∀ᶠ j in atTop, GoodScale (surface (body hD)) U R n (s j) ∧
       b*Real.exp (-s j) ≤ h j ∧ h j ≤ c*Real.exp (-s j)) :
    ∃ (k : ℕ → ℕ) (l : ℕ → ℝ) (d : ChordSides) (C : ℝ),
      StrictMono k ∧ ChordPair A B a (h ∘ k) l d ∧ 0 < C ∧
      (∀ u > 0, d.left u + d.right u ≤ chordEnvelope C u) ∧
      (1/R^9)*(d.left 1+d.right 1) < d.left (1/R^9)+d.right (1/R^9) ∧
      ∀ γ > (0:ℝ), ChordBound D n (fun j => h (k j)/γ) l := by
  obtain ⟨C,s₀,hC,get⟩ := prescribed_profiles hD pU hR pb pc gap
  obtain ⟨N,tail⟩ := eventually_atTop.mp ((big.eventually (eventually_ge_atTop s₀)).and good)
  let t (j : ℕ) := j + N
  have mono : StrictMono t := fun _ _ lt => Nat.add_lt_add_right lt N
  have late j := tail (t j) (Nat.le_add_left _ _)
  have hi := big.comp mono.tendsto_atTop
  obtain ⟨r,w,τ,d,str,scale,shrink,thin,ends,bend,_⟩ := get pd (fun _ => n) (s ∘ t)
    (h ∘ t) (fun _ => A) hi (fun _ => hn) (fun j => (late j).1) (fun j => (late j).2.1)
    (fun j => (late j).2.2.1) (fun j => (late j).2.2.2)
  have ph j := (mul_pos pb (Real.exp_pos _)).trans_le (late j).2.2.1
  have small : Tendsto (h ∘ t) atTop (𝓝 0) := by
    have top : Tendsto (fun j => c * Real.exp (-(s ∘ t) j)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hi).const_mul c
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds top
      (fun j => (ph j).le) (fun j => (late j).2.2.2)
  have narrow := narrow_of_atomless atom shrink (l := w)
    (fun j => (scale j).2.1) (fun j => (scale j).2.2.2.2)
  have sc : ThinScales (h ∘ (t ∘ τ)) (w ∘ τ) :=
    ⟨fun j => ph _,fun j => (scale _).2.1,small.comp str.tendsto_atTop,
      narrow.comp str.tendsto_atTop,thin.comp str.tendsto_atTop⟩
  have first : A.Converges (h ∘ (t ∘ τ)) (w ∘ τ) d := fun u pu => (ends u pu).2
  refine ⟨t ∘ τ,w ∘ τ,d,C,mono.comp str,⟨sc,first,first.opposite hD pd shear flip ra rb
    pa comp sc.height sc.width sc.small⟩,hC,fun u pu => (ends u pu).1,bend,?_⟩
  intro γ pγ
  obtain ⟨L,pl,bound⟩ := balanced_growth hD pU (div_pos pc pγ)
  refine ⟨L,pl,?_⟩
  intro j u pu
  obtain ⟨p,q,z,lo,up⟩ := scale (τ j)
  exact (bound hn (late (τ j)).2.1 p q z lo up (div_pos (ph (τ j)) pγ)
    (by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (late (τ j)).2.2.2 pγ.le)
    u pu).2

end Matheron.Contact
