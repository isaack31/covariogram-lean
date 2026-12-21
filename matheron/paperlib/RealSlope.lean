import EscapingBands

/-! A single exceptional set of slopes for the whole sequence of shifts.
Outside it, each parallel line has zeros at arbitrarily large radii. -/
open Set MeasureTheory Filter Metric Module Matheron.Contact
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Liu

local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)

theorem real_slope_basis {b : C(E,ℝ)} (rank : finrank ℝ (directions (summand b)) = 4) :
    ∃ B : OrthonormalBasis (Fin 2) ℝ (directions (summand b))ᗮ,
      (∀ i ∈ horizontal b, ∃ s t : ℂ, i = s • axis (B 0 : E) + t • axis (B 1 : E)) ∧
      (∀ t : ℝ, ∃ u ∈ (directions (summand b))ᗮ,
        axis (B 0 : E) + (t : ℂ) • axis (B 1 : E) = axis u) := by
  let D := directions (summand b)
  have dim : finrank ℝ Dᗮ = 2 := by
    have e := D.finrank_add_finrank_orthogonal
    rw [show finrank ℝ D = 4 from rank,finrank_euclideanSpace_fin] at e
    omega
  let B : OrthonormalBasis (Fin 2) ℝ Dᗮ :=
    (stdOrthonormalBasis ℝ Dᗮ).reindex (finCongr dim)
  refine ⟨B,?_,?_⟩
  · intro i hi
    refine ⟨i (B 0),i (B 1),?_⟩
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨y,hy,z,hz,e⟩ := D.exists_add_mem_mem_orthogonal x
    have rep : ⟪(B 0:E),z⟫ • (B 0:E) + ⟪(B 1:E),z⟫ • (B 1:E) = z := by
      have a := B.sum_repr' (⟨z,hz⟩ : Dᗮ)
      rw [Fin.sum_univ_two] at a
      exact congrArg (fun w : Dᗮ => (w:E)) a
    have h := congrArg i rep
    rw [map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul] at h
    change i x = i (B 0) * (⟪(B 0:E),x⟫:ℂ) + i (B 1) * (⟪(B 1:E),x⟫:ℂ)
    have orth (j : Fin 2) := (D.mem_orthogonal' _).mp (B j).property y hy
    rw [e,map_add,hi y hy,zero_add,inner_add_right,inner_add_right,
      orth 0,orth 1,zero_add,zero_add,← h]
    ring
  · intro t
    exact ⟨(B 0:E) + t • (B 1:E),Dᗮ.add_mem (B 0).property
      (Dᗮ.smul_mem t (B 1).property),by rw [axis_scale,map_add]⟩

theorem far_zero {f : ℂ → ℂ} (ray : Ray f) (inf : {w | f w = 0}.Infinite) (R : ℝ) :
    ∃ w, R < ‖w‖ ∧ f w = 0 := by
  obtain ⟨D,mem,_⟩ := ray.occurrences R
  obtain ⟨s,big⟩ := ray.unbounded_count inf D.card
  obtain ⟨S,_,eq⟩ := ray.occurrences (Real.exp s)
  by_contra! h
  have incl : S ⊆ D := by
    intro x _
    apply (mem x).mpr
    by_contra! less
    have pos : 0 < mult f x.1 := x.2.pos
    rw [ray.mult_eq,analyticOrderAt_eq_zero.mpr (Or.inr (h x.1 less))] at pos
    exact (lt_irrefl 0) pos
  rw [← eq,Int.cast_natCast] at big
  exact (not_lt_of_ge (Nat.cast_le.mpr (Finset.card_le_card incl) : (S.card:ℝ) ≤ D.card))
    ((lt_add_one _).trans_le big)

/-- For each nonexceptional real slope the direction is fixed for all
indices and all lower bounds on the radius. -/
def FixedRays (g : V → ℂ) (b : C(E,ℝ)) : Prop :=
  ∃ (B : OrthonormalBasis (Fin 2) ℝ (directions (summand b))ᗮ)
    (v : ℕ → V) (S : Set ℝ), Tendsto v atTop (𝓝 0) ∧ (∀ j, bar (v j) = v j) ∧
    S.Countable ∧ ∀ t ∉ S, ∀ j, ∀ R : ℝ, ∃ w : ℂ, R < ‖w‖ ∧
      g (v j + w • axis ((B 0 : E) + t • (B 1 : E))) = 0

theorem BandEscape.fixed_rays {b : C(E,ℝ)} {g : V → ℂ} (esc : BandEscape g b)
    (rank : finrank ℝ (directions (summand b)) = 4) (ht : FiniteType g)
    (an : AnalyticOnNhd ℂ g univ) (unit : g 0 ≠ 0) : FixedRays g b := by
  obtain ⟨B,span,dirs⟩ := real_slope_basis rank
  obtain ⟨v,hv,real,rare,_⟩ := esc
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hv.eventually ((an 0 (mem_univ _)).continuousAt.eventually_ne unit))
  let l := axis (B 0 : E)
  let r := axis (B 1 : E)
  let u (j : ℕ) := v (j+N)
  have nv (j : ℕ) : g (u j) ≠ 0 := hN _ (Nat.le_add_left _ _)
  let bad (j : ℕ) := {z : ℂ | {w : ℂ | g (u j + w • (l + z • r)) = 0}.Finite}
  have few (j : ℕ) : (bad j).Countable :=
    (ht.exceptional_slopes an (u j) l r (nv j)
      (sparse_chart_infinite (real _) (rare _) span dirs)).2
  refine ⟨B,u,Complex.ofReal ⁻¹' (⋃ j, bad j),hv.comp (tendsto_add_atTop_nat N),
    fun j => real _,(countable_iUnion few).preimage Complex.ofReal_injective,?_⟩
  intro t good j R
  have ray : Ray (chartRay g (u j) l r t) := ht.shifted_ray an _ _ (nv j)
  have infinite : {w | chartRay g (u j) l r t w = 0}.Infinite := by
    intro fin
    apply good
    exact mem_iUnion.mpr ⟨j,fin.subset fun w hw => by
      change g (u j + w • (l + (t : ℂ) • r)) = 0 at hw
      change chartRay g (u j) l r t w = 0
      rw [chartRay,hw,zero_div]⟩
  obtain ⟨w,large,h⟩ := far_zero ray infinite R
  refine ⟨w,large,?_⟩
  rw [map_add,← axis_scale]
  exact (div_eq_zero_iff.mp h).resolve_right (nv j)

end Matheron.Liu
