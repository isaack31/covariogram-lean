import PlanarChords
import Mathlib.Analysis.Convex.Slope

/-! Convex combinations of the two ends of parallel chords give
concavity on a positive interval common to all supporting directions. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem width_concave {D : Set (ℝ × ℝ)} (k : IsCompact D) (cv : Convex ℝ D)
    {H : ℝ} (top : (0,0) ∈ D) (ctr : (0,H) ∈ D) :
    ConcaveOn ℝ (Ioc 0 (H/2)) (chordWidth D) := by
  refine ⟨convex_Ioc _ _,?_⟩
  intro x hx y hy a b ha hb eq
  have hz : a*x+b*y ∈ Ioc 0 (H/2) := convex_Ioc (𝕜 := ℝ) _ _ hx hy ha hb eq
  have ends (t : ℝ) (ht : t ∈ Ioc 0 (H/2)) :=
    chord_ends k cv top ctr ht.1 (by linarith [ht.2])
  obtain ⟨u,v,xu,xv,_,ex⟩ := ends x hx
  obtain ⟨s,t,ys,yt,_,ey⟩ := ends y hy
  obtain ⟨U,L,_,_,bound,ez⟩ := ends _ hz
  have hi := (bound (a*u+b*s) (cv xu ys ha hb eq)).2
  have lo := (bound (a*(-v)+b*(-t)) (cv xv yt ha hb eq)).1
  simp only [smul_eq_mul,ex,ey,ez]
  linarith only [hi,lo]

theorem uniform_concavity {K : Set E} (hK : Body K) :
    ∃ d : ℝ, 0 < d ∧ ∀ n : E, ‖n‖ = 1 →
      ConcaveOn ℝ (Ioc 0 d) (chordDiameter K n) := by
  obtain ⟨c,hc⟩ := hK.full
  obtain ⟨ρ,pρ,ins⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨R,out⟩ := hK.compact.isBounded.subset_closedBall c
  refine ⟨ρ/2,half_pos pρ,fun n hn => ?_⟩
  obtain ⟨A,_,hp,mid,large,_,depth⟩ := centered_chart hK hn pρ ins out
  have inside := interior_subset hc
  have top : (0,0) ∈ A.coords '' K := ⟨_,hp,A.origin⟩
  have ctr : (0,A.depth c) ∈ A.coords '' K := ⟨_,inside,by rw [ArcChart.coords,mid]⟩
  have cv := width_concave (hK.compact.image A.continuous_coords) (A.image_convex hK.convex) top ctr
  have agree (t : ℝ) (ht : t ∈ Ioc 0 (ρ/2)) :
      chordDiameter K n t = chordWidth (A.coords '' K) t := by
    have e : chordDiameter K n t = diam (A.chord K t) := by
      simp only [chordDiameter,ArcChart.chord,depth]
    rw [e]
    exact A.chord_diameter hK.compact hK.convex hp inside mid ht.1 (by linarith [ht.2])
  have sub : Ioc (0:ℝ) (ρ/2) ⊆ Ioc 0 (A.depth c/2) :=
    fun _ hx => ⟨hx.1,by linarith [hx.2]⟩
  refine ⟨convex_Ioc _ _,?_⟩
  intro x hx y hy a b ha hb eq
  rw [agree _ hx,agree _ hy,agree _ (convex_Ioc (𝕜 := ℝ) _ _ hx hy ha hb eq)]
  exact cv.2 (sub hx) (sub hy) ha hb eq

end Matheron.Contact
