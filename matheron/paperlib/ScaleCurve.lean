import BranchZeros
import GenericContacts
import Mathlib.LinearAlgebra.Lagrange

/-! A smaller section has no zero on the first curve of a larger
homothetic section. A polynomial in slope then prevents the larger
scale from recurring infinitely often. -/
open Set MeasureTheory Filter Polynomial
open scoped Topology
noncomputable section
namespace Matheron.Boundary
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : Set E} {u : ℝ → E →L[ℝ] ℂ} {S : Set ℝ}

/-- The measures may vary with the slope. The test parameter is chosen
after countably many of them and is common to the entire sequence. -/
theorem SignTest.finite_slopes (test : SignTest T u) (kt : IsCompact T)
    (an : AnalyticOnNhd ℝ u univ) (B : ℝ → ℂ[X]) {x : ℝ}
    (small : ∀ t, (B t).eval (x:ℂ) ≠ 0)
    (cover : ∀ s ∈ S, ∃ μ : Measure ↥(frontier T), IsProbabilityMeasure μ ∧
      ∀ t, (B t).eval (s:ℂ) = 0 ∨ (∫ y, Complex.exp (u t y) ∂μ) = 0) :
    S.Finite := by
  by_contra inf
  let e := (show S.Infinite from inf).natEmbedding
  choose μ prob hits using fun j => cover (e j) (e j).property
  obtain ⟨t,out⟩ := test.uncovered kt an μ prob
  have inj : Function.Injective (fun j => ((e j : ℝ) : ℂ)) :=
    Complex.ofReal_injective.comp (Subtype.val_injective.comp e.injective)
  have eq : B t = 0 := by
    refine eq_of_infinite_eval_eq _ _ ((infinite_range_of_injective inj).mono ?_)
    rintro _ ⟨j,rfl⟩
    exact ((hits j t).resolve_right (out j)).trans eval_zero.symm
  exact small t (by rw [eq,eval_zero])

/-- Once the scales are countable, continuity on the good slopes
leaves no room for any larger value with a finite level set. -/
theorem constant_scales {f : ℝ → ℝ} (good : S ∈ residual ℝ)
    (cont : ContinuousOn f S) (count : (f '' S).Countable)
    (finite : ∀ x ∈ S, ∀ b ∈ f '' S, f x < b → {s ∈ S | f s = b}.Finite) :
    ∀ x ∈ S, ∀ y ∈ S, f x = f y := by
  have le (x) (hx : x ∈ S) (y) (hy : y ∈ S) : f y ≤ f x := by
    by_contra! lt
    let A := {s ∈ S | f x < f s}
    have tiny : A.Countable := by
      have h : (⋃ b ∈ f '' S ∩ Ioi (f x), {z ∈ S | f z = b}).Countable :=
        (count.mono inter_subset_left).biUnion fun b hb => (finite x hx b hb.1 hb.2).countable
      apply h.mono
      intro s hs
      simp only [mem_iUnion,exists_prop,mem_ofPred_eq]
      exact ⟨f s,⟨⟨s,hs.1,rfl⟩,hs.2⟩,hs.1,rfl⟩
    have off : (⋂ t ∈ A, ({t}ᶜ : Set ℝ)) ∈ residual ℝ :=
      (countable_bInter_mem tiny).mpr fun t _ => residual_of_dense_open
        isOpen_compl_singleton (dense_compl_singleton _)
    have near : ∀ᶠ z in 𝓝[S] y, f x < f z := (cont y hy).eventually (lt_mem_nhds lt)
    obtain ⟨U,hu,inc⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp near
    obtain ⟨z,zu,zs,away⟩ := mem_closure_iff_nhds.mp
      (dense_of_mem_residual (inter_mem good off) y) U hu
    exact mem_iInter₂.mp away z ⟨zs,inc ⟨zu,zs⟩⟩ rfl
  exact fun x hx y hy => le_antisymm (le y hy x hx) (le x hx y hy)

end Matheron.Boundary
