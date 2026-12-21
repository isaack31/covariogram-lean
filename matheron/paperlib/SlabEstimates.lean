import ArcCoordinates
import TangentRows

open Set Filter Metric
open scoped Topology
noncomputable section
namespace Matheron.Contact
open Tangential
local notation "X₆" => EuclideanSpace ℝ (Fin 6)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "Frame" => (X₆ ≃L[ℝ] (Plane × Y))
local notation "V" => (X₆ →L[ℝ] ℂ)

/-- Common bounds for the two physical exponents and the four transverse coordinates. -/
theorem paired_slab_bounds {K L : Set X₆} (hk : IsCompact K) (hl : IsCompact L)
    (e : Frame) (o o' : X₆) (A A' : ArcChart) {y : Point}
    {v : Input → V} {b : Input → ℂ} {v₀ : V} {b₀ : ℂ}
    (hv : Tendsto v (near y) (𝓝 v₀)) (hb : Tendsto b (near y) (𝓝 b₀)) :
    ∃ B J : ℝ, 0 ≤ B ∧ ∀ᶠ i in near y,
      (∀ x ∈ K, ‖v i (x-o) - b i * (A.depth (e x).1 : ℂ)‖ ≤ J ∧
        ∀ k : Fin 4, |(e x).2 k| ≤ B) ∧
      (∀ x ∈ L, ‖(-v i) (x-o') - b i * (A'.depth (e x).1 : ℂ)‖ ≤ J ∧
        ∀ k : Fin 4, |(e x).2 k| ≤ B) := by
  let F (z : (V × ℂ) × X₆) : ℂ × ℂ × Y :=
    (z.1.1 (z.2-o) - z.1.2 * (A.depth (e z.2).1 : ℂ),
     -(z.1.1 (z.2-o')) - z.1.2 * (A'.depth (e z.2).1 : ℂ), (e z.2).2)
  have ev (p : X₆) : Continuous (fun z : (V × ℂ) × X₆ => z.1.1 (z.2-p)) :=
    continuous_fst.fst.clm_apply (continuous_snd.sub continuous_const)
  have dep (U : ArcChart) : Continuous (fun z : (V × ℂ) × X₆ =>
      z.1.2 * (U.depth (e z.2).1 : ℂ)) :=
    continuous_fst.snd.mul (Complex.continuous_ofReal.comp
      (U.continuous_coords.snd.comp (e.continuous.comp continuous_snd).fst))
  have cf : Continuous F := ((ev o).sub (dep A)).prodMk
    (((ev o').neg.sub (dep A')).prodMk (e.continuous.comp continuous_snd).snd)
  obtain ⟨J,bd⟩ := ((isCompact_closedBall (v₀,b₀) 1).prod (hk.union hl)).exists_bound_of_continuousOn
    cf.continuousOn
  have parts (z : ℂ × ℂ × Y) (hz : ‖z‖ ≤ J) :
      ‖z.1‖ ≤ J ∧ ‖z.2.1‖ ≤ J ∧ ∀ k : Fin 4, |z.2.2 k| ≤ max 0 J := by
    simp only [Prod.norm_def,max_le_iff] at hz
    refine ⟨hz.1,hz.2.1,fun k => ?_⟩
    rw [← Real.norm_eq_abs]
    exact ((PiLp.norm_apply_le z.2.2 k).trans hz.2.2).trans (le_max_right _ _)
  refine ⟨max 0 J,J,le_max_left _ _,?_⟩
  filter_upwards [(hv.prodMk_nhds hb).eventually (closedBall_mem_nhds _ zero_lt_one)] with i hi
  constructor
  · intro x hx
    have h := parts _ (bd ((v i,b i),x) ⟨hi,Or.inl hx⟩)
    exact ⟨h.1,h.2.2⟩
  intro x hx
  have h := parts _ (bd ((v i,b i),x) ⟨hi,Or.inr hx⟩)
  exact ⟨h.2.1,h.2.2⟩

end Matheron.Contact
