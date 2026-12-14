import LensLobes
import Mathlib.Topology.Compactness.Compact

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {ρ l u q : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {K : Set ℝ}

/-- The two heights vary independently. Compactness gives a *single*
neighbourhood in their product, uniformly over both inner lobes. -/
theorem moving_lobes (s : HasCompactSupport ρ) (cl : ContinuousAt l 0)
    (cu : ContinuousAt u 0) (op : IsOpen K)
    (inside : ∀ x ∈ tsupport ρ, 0 < x ∧ l 0+x ∈ K ∧ u 0-x ∈ K)
    (flat : ∀ᶠ h in 𝓝 (0:ℝ), ∀ z ∈ K, f h z = q h)
    (outside : ∀ h z, z < l h ∨ u h < z → f h z = 0) :
    ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), OnInnerLobes (f p.2) ρ (l p.1) (u p.1) (q p.2) := by
  unfold OnInnerLobes
  apply s.isCompact.eventually_forall_of_forall_eventually
  intro x hx
  obtain ⟨px,a,b⟩ := inside x hx
  let L := 𝓝 (((0,0),x) : (ℝ × ℝ) × ℝ)
  have first : Tendsto (fun v => v.1.1) L (𝓝 (0:ℝ)) :=
    (continuous_fst.comp continuous_fst).tendsto _
  have second : Tendsto (fun v => v.1.2) L (𝓝 (0:ℝ)) :=
    (continuous_snd.comp continuous_fst).tendsto _
  have shift : Tendsto (fun v => v.2) L (𝓝 x) := continuous_snd.tendsto _
  have l₁ := cl.tendsto.comp first
  have u₁ := cu.tendsto.comp first
  have left := ((cl.tendsto.comp second).sub (l₁.sub shift)).eventually
    (lt_mem_nhds (show 0 < l 0-(l 0-x) by simpa using px))
  have right := ((u₁.add shift).sub (cu.tendsto.comp second)).eventually
    (lt_mem_nhds (show 0 < u 0+x-u 0 by simpa using px))
  filter_upwards [second.eventually flat,(l₁.add shift).eventually (op.mem_nhds a),
    (u₁.sub shift).eventually (op.mem_nhds b),left,right] with v c i j a b
  exact ⟨⟨c _ i,outside _ _ (.inl (sub_pos.mp a))⟩,
    c _ j,outside _ _ (.inr (sub_pos.mp b))⟩

end Matheron.Fibre.Modes.Horizontal
