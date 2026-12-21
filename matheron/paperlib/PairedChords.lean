import TangentChords
import HalfLimit

/-! The second pole has the same two limiting half chords in its
opposite frame, with both spatial scales multiplied by the ratio. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {D : Set Plane} {n : Plane} {δ M : ℝ} {a : ℝ}

def SideChart.Converges (A : SideChart D n δ M) (h l : ℕ → ℝ) (d : ChordSides) : Prop :=
  ∀ u > 0, Tendsto (fun j => A.left (h j*u)/l j) atTop (𝓝 (d.left u)) ∧
    Tendsto (fun j => A.right (h j*u)/l j) atTop (𝓝 (d.right u))

theorem support_chord_upper {A : SideChart D n δ M} {B : SideChart D (-n) δ M}
    (hD : Body D) (pos : 0 < δ) (shear : A.chart.q = B.chart.q)
    (flip : B.chart.e 0 = -A.chart.e 0)
    (ra : RegularPole D A.chart.p n)
    (ratio : SupportRatio D A.chart.p B.chart.p n a) {b : ℝ} (pb : 0 < b) (hb : a < b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), B.left (b*t) ≤ b * A.left t ∧ B.right (b*t) ≤ b * A.right t := by
  have cmp : ∀ᶠ v in 𝓝 (-n), b⁻¹ * supportValue D B.chart.p v ≤ supportValue D A.chart.p (-v) := by
    have neg : Tendsto (fun v : Plane => -v) (𝓝 (-n)) (𝓝 n) := by
      simpa using continuous_neg.tendsto (-n)
    filter_upwards [neg.eventually (ratio.2 b hb)] with v hv
    rwa [neg_neg,← inv_mul_le_iff₀ pb] at hv
  have up := support_chord_comparison hD B A pos (neg_neg n).symm shear.symm
    (by rw [flip,neg_neg]) ra (inv_pos.mpr pb) cmp
  have scale : Tendsto (fun t => b*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ht : Tendsto (fun t : ℝ => b*t) (𝓝 0) (𝓝 (b*0)) :=
        (continuous_const.mul continuous_id).tendsto _
      rw [mul_zero] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos pb ht
  filter_upwards [scale.eventually up] with t ht
  rwa [inv_mul_cancel_left₀ pb.ne',inv_mul_le_iff₀ pb,inv_mul_le_iff₀ pb] at ht

theorem SideChart.Converges.opposite {A : SideChart D n δ M} {B : SideChart D (-n) δ M}
    {h l : ℕ → ℝ} {d : ChordSides} (lim : A.Converges h l d)
    (hD : Body D) (pos : 0 < δ) (shear : A.chart.q = B.chart.q)
    (flip : B.chart.e 0 = -A.chart.e 0)
    (ra : RegularPole D A.chart.p n) (rb : RegularPole D B.chart.p (-n))
    (pa : 0 < a) (ratio : SupportRatio D A.chart.p B.chart.p n a)
    (ph : ∀ j, 0 < h j) (pl : ∀ j, 0 < l j) (zero : Tendsto h atTop (𝓝 0)) :
    B.Converges (fun j => a*h j) (fun j => a*l j) d := by
  have lo (b) (hb : b ∈ Ioo (0:ℝ) a) :=
    support_chord_comparison hD A B pos rfl shear flip rb hb.1 (ratio.1 b hb)
  have hi (b) (hb : a < b) := support_chord_upper hD pos shear flip ra ratio (pa.trans hb) hb
  intro u pu
  exact ⟨half_limit d.lc pa ph pl zero (fun t pt => (lim t pt).1)
      (fun b hb => (lo b hb).mono fun _ h => h.1) (fun b hb => (hi b hb).mono fun _ h => h.1) u pu,
    half_limit d.rc pa ph pl zero (fun t pt => (lim t pt).2)
      (fun b hb => (lo b hb).mono fun _ h => h.2) (fun b hb => (hi b hb).mono fun _ h => h.2) u pu⟩

end Matheron.Contact
