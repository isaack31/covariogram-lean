import PoleGraph
import ContactScalings

/-! Transform limits on actual four-dimensional fibres at the two
regular poles. Each test has its own vertical weight and horizontal drift. -/
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Tangential
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => EuclideanSpace ℝ (Fin 4)
variable {K : Set (Plane × Fibre)} {n : Plane} {δ M a : ℝ} {h l : ℕ → ℝ} {d : ChordSides}

def PoleMean (K : Set (Plane × Fibre)) (A : ArcChart) : Prop :=
  BoundaryMean (boundaryError K A.p (endPoint A (poleDepth (Prod.fst '' K) A)))

def poleField (K : Set (Plane × Fibre)) (A : ArcChart) (h l : ℕ → ℝ)
    (g : Fibre → ℂ) (u v : Input → ℂ) : Field :=
  fun i z => baseWeight l h u v i z *
    ∫ y in sec4 K (A.fromEnd (l i.1) (h i.1) z), g y

def PoleLimits (K : Set (Plane × Fibre)) (A : ArcChart) (h l : ℕ → ℝ) (d : ChordSides) : Prop :=
  ∀ (g : Fibre → ℂ) (u v : Input → ℂ), Continuous g →
    (∀ y, ∃ B, ∀ᶠ i in near y, ‖u i‖ ≤ B ∧ ‖v i‖ ≤ B) →
    SectionLimit d (poleField K A h l g u v) (∫ y in sec4 K A.p, g y)

theorem pole_limits (k : IsCompact K) (cv : Convex ℝ K) (base : Body (Prod.fst '' K))
    (S : SideChart (Prod.fst '' K) n δ M) (pd : 0 < δ)
    (reg : RegularPole (Prod.fst '' K) S.chart.p n) (mean : PoleMean K S.chart)
    (sc : ThinScales h l) (lim : S.Converges h l d) : PoleLimits K S.chart h l d := by
  obtain ⟨graph,cb,zero,_⟩ := regular_graph base S reg
  exact fun _ _ _ weight bd => SectionLimit.of_graph k cv base pd S graph cb zero mean
    sc.height sc.width sc.small sc.narrow sc.ratio d lim weight bd

theorem paired_fields (k : IsCompact K) (cv : Convex ℝ K) (base : Body (Prod.fst '' K))
    {A : SideChart (Prod.fst '' K) n δ M} {B : SideChart (Prod.fst '' K) (-n) δ M}
    (pd : 0 < δ) (pa : 0 < a) (ra : RegularPole (Prod.fst '' K) A.chart.p n)
    (rb : RegularPole (Prod.fst '' K) B.chart.p (-n))
    (ma : PoleMean K A.chart) (mb : PoleMean K B.chart) (pair : ChordPair A B a h l d) :
    PoleLimits K A.chart h l d ∧
      PoleLimits K B.chart (fun j => a*h j) (fun j => a*l j) d :=
  ⟨pole_limits k cv base A pd ra ma pair.scales pair.first,
    pole_limits k cv base B pd rb mb (pair.scales.mul pa) pair.second⟩

end Matheron.Contact.Tangential
