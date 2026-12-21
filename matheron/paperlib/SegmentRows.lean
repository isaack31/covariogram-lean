import ResidueRows

/-! Fix one rod in the first family before selecting the generic
normals in the second. Both signs are then available, and the same set
of slopes works simultaneously for every complex frequency. -/
open Set Filter MeasureTheory Matheron.Contact Matheron.Liu Matheron.Boundary
  Matheron.Boundary.Endpoint
open scoped Topology Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
variable {I J : Set (X × X)} {F : Family I} {G : Family J}

def RegularRodRows (F : Family I) (G : Family J) : Prop :=
  ∀ (i : F.idx) (a : X), F.sets i = rod a →
    ∃ S ∈ residual ℝ, S ⊆ G.slopes ∧
      ∀ j l : G.idx, G.slope j ∈ S → G.slope l ∈ S → normal l = -normal j →
      ∀ b d : X, G.sets j = rod b → G.sets l = rod d →
      ∀ v : X, ∀ᶠ t : ℝ in atTop,
        let w := frequency (transverse a) v t
        w (a+a) ≠ 0 → Complex.exp (w (a+a)) = 1 →
          ¬ RowZero (verticalSum J (F.sets i)) (normal j) w

theorem CentredGrid.regular_rods (grid : CentredGrid F G) (hj : FullPlot J) :
    RegularRodRows F G := by
  intro i a ai
  let e : Y ≃ₗ[ℝ] (X × X) := LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod])
  obtain ⟨S,hS,lim⟩ := eventually_iff_exists_mem.mp
    (PlanePeak.added e.toContinuousLinearEquiv hj.compact hj.convex hj.base_body
      (rod_compact a) (convex_segment _ _) (show (rod a).Nonempty from
        ⟨a,right_mem_segment ℝ (-a) a⟩))
  have side (j : G.idx) (ok : G.slope j ∈ S) (b : X) (bj : G.sets j = rod b) :
      ShiftLimit J (normal j) (G.shift j) a b := by
    have body := grid.body i j
    rw [ai,bj] at body
    have shape := G.section_eq j
    change sliceAt J (G.point j) = G.sets j + {G.shift j} at shape
    rw [bj] at shape
    obtain ⟨mem,top,uniq⟩ := G.exposed j
    have peak : strictPeak J (normal j) (G.point j) :=
      ⟨mem,fun x hx le => uniq x hx (fun y hy => (top y hy).trans le)⟩
    exact shift_limit J _ _ _ a b body shape (lim _ ok j.2 (Sign.ne j.2) _ peak)
  refine ⟨S ∩ G.slopes,inter_mem hS G.generic,inter_subset_right,?_⟩
  intro j l hj' hl' opp b d bj dl v
  have lp := side j hj'.1 b bj
  have lm := side l hl'.1 d dl
  rw [opp] at lm
  have ex := grid.excludes hj i j l opp a b d ai bj dl v
  rw [ai,bj,dl] at ex
  rw [ai]
  filter_upwards [ex] with t no
  intro w nz per row
  exact no (row.residues hj lp lm nz per)

end Matheron.DoubleTilt
