import ZeroPlateau
import LadderEndpoint

/-! A zero forces affine bands. We work directly on finite sublevels,
without differentiating their lengths or taking an Abel limit. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
open Jumps

/-- Two centered sublevel descriptions and their spatial truncations.
The base lengths may be nonzero. We require positive total length at
the end of the first period. -/
structure SublevelPair (A B : ℝ → ℂ) (a t : ℝ) where
  ψ : ℝ → ℝ
  measurable : Measurable ψ
  l : Half ψ
  r : Half ψ
  live : 0 < l.length 1 + r.length 1
  first : ∀ᶠ d in 𝓝 (0:ℝ),
    Tendsto (fun n => ‖l.cut 1 d n + r.cut 1 d n‖) atTop (𝓝 ‖A (t+d)‖)
  second : ∀ᶠ d in 𝓝 (0:ℝ),
    Tendsto (fun n => ‖l.cut a d n + r.cut a d n‖) atTop (𝓝 ‖B (t+d)‖)

theorem SublevelPair.affine {A B : ℝ → ℂ} {a t : ℝ} (p : SublevelPair A B a t)
    (hz : A t = 0) : AffineAtZero A B a t := by
  have zero : Tendsto (fun n => ‖p.l.cut 1 0 n + p.r.cut 1 0 n‖) atTop (𝓝 0) := by
    simpa [hz] using p.first.self_of_nhds
  obtain ⟨both,hl,hr⟩ := p.l.vanishing p.r p.measurable zero
  have live : 0 < p.l.slope 0 ∨ 0 < p.r.slope 0 := by
    simp only [Half.slope, Half.length, grid_zero, hl, hr, sub_zero]
    rcases lt_or_ge 0 (p.l.length 1) with l|l
    · exact Or.inl (div_pos l (by positivity))
    exact Or.inr (div_pos (show 0 < p.r.length 1 by linarith [p.live]) (by positivity))
  let P : Ladder := ⟨p.l.side hl,p.r.side hr,live⟩
  exact ⟨P,p.ψ,p.l.affine hl (fun n => (both n).1),p.r.affine hr (fun n => (both n).2),
    p.first,p.second⟩

end Matheron.Contact
