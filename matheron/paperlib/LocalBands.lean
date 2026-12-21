import GoodCentres
import ZeroFreeBands

/-! From zero-free local bands on a compact angular patch to
finiteness on every radial line of the affine chart. -/
open Set MeasureTheory Metric Filter Matheron.Contact
open scoped Topology
noncomputable section
namespace Matheron.Liu

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "V" => (E →L[ℝ] ℂ)

/-- A local assumption on the actual shifted function. At a good
scale the log radius may vary by one. No global zero counts or
projective measures occur in this condition. -/
def ClearPatch (g : V → ℂ) (v l r : V) : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
    (μ : Measure X) (_ : IsFiniteMeasure μ) (P : AngularPatch μ) (K R ε s₀ : ℝ),
    max 131072 (Real.exp 1) ≤ K ∧ 2 ≤ R ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ y ∈ P.F, ∀ s ≥ s₀, GoodScale μ K R y s → ∀ t : ℝ, |t-s| ≤ 1 →
      ∀ z ∈ closedBall (P.x y : ℂ) (radiusAt ε t), ∀ w ∈ sphere (0:ℂ) (Real.exp t),
        g (v + w • (l + z • r)) ≠ 0

theorem ClearPatch.covering {g : V → ℂ} {v l r : V} (patch : ClearPatch g v l r)
    (ht : FiniteType g) (an : AnalyticOnNhd ℂ g univ) (nv : g v ≠ 0) :
    AngularCovering (diskCount g v l r) := by
  obtain ⟨X,m,b,o,μ,fin,P,K,R,ε,s₀,hk,hr,he,sm,free⟩ := patch
  let H (y : ℂ) (t : ℝ) := ∀ z ∈ closedBall y (radiusAt ε t),
    ∀ w ∈ sphere (0:ℂ) (Real.exp t), g (v + w • (l + z • r)) ≠ 0
  apply P.covering hk hr he sm H free
  intro y a b ab h
  have pos (t : ℝ) : 0 ≤ radiusAt ε t := (mul_pos he (Real.exp_pos _)).le
  apply ht.anchor_counts an v l r nv he y ab
  · exact fun t ht => h t ht y (mem_closedBall_self (pos t))
  · intro t ht
    rcases (show t = a ∨ t = b by simpa using ht) with rfl|rfl
    · exact h _ ⟨le_rfl,ab⟩
    · exact h _ ⟨ab,le_rfl⟩

theorem FiniteType.uniform_on_chart {g : V → ℂ} (ht : FiniteType g)
    (an : AnalyticOnNhd ℂ g univ) {v l r : V} (nv : g v ≠ 0)
    (patch : ClearPatch g v l r) :
    ∃ k : ℕ, ∀ z s, diskCount g v l r z s < (k:ℝ)+1 :=
  ht.bounded_counts an v l r nv (patch.covering ht an nv)

theorem FiniteType.finite_on_chart {g : V → ℂ} (ht : FiniteType g)
    (an : AnalyticOnNhd ℂ g univ) {v l r : V} (nv : g v ≠ 0)
    (patch : ClearPatch g v l r) (z : ℂ) :
    {w : ℂ | g (v + w • (l + z • r)) = 0}.Finite := by
  by_contra inf
  obtain ⟨k,bound⟩ := ht.uniform_on_chart an nv patch
  obtain ⟨y,s,large⟩ := ht.large_chart an v l r nv ⟨z,inf⟩ k
  exact (bound y s).not_ge large

/-- In the sparse case the remaining input is a real horizontal
chart with a local exclusion of zeros on a positive-mass patch. -/
def LocalBands (g : V → ℂ) (b : C(E,ℝ)) : Prop :=
  ∀ᶠ v in 𝓝 (0 : V), bar v = v → SparseFiniteRays g b v →
    ∃ (l r : V), (∀ i ∈ horizontal b, ∃ s t : ℂ, i = s • l + t • r) ∧
      (∀ t : ℝ, ∃ u ∈ (directions (summand b))ᗮ, l + (t : ℂ) • r = axis u) ∧
      ClearPatch g v l r

theorem LocalBands.input {g : V → ℂ} {b : C(E,ℝ)}
    (bands : LocalBands g b) (ht : FiniteType g) (an : AnalyticOnNhd ℂ g univ)
    (unit : g 0 ≠ 0) : AngularInput g b := by
  filter_upwards [bands,(an 0 (mem_univ _)).continuousAt.eventually_ne unit] with v h nv real rare
  obtain ⟨l,r,span,dirs,patch⟩ := h real rare
  obtain ⟨z,inf⟩ := sparse_chart_infinite real rare span dirs
  exact (inf (ht.finite_on_chart an nv patch z)).elim

end Matheron.Liu
