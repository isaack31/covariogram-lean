import ShortBands
import SortedCounts

/-! A diffuse covering gives a common bound for the actual disk
counts. Any one infinite ray would violate this bound. -/
open MeasureTheory Set Filter Matheron.Contact
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Liu

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "V" => (E →L[ℝ] ℂ)

def diskCount (g : V → ℂ) (v l r : V) (z : ℂ) (t : ℝ) : ℝ :=
  (↑(∑ᶠ u, MeromorphicOn.divisor (fun w : ℂ => g (v + w • (l + z • r)) / g v)
    (Metric.closedBall 0 (Real.exp t)) u) : ℝ)

theorem FiniteType.local_count {g : V → ℂ} (ht : FiniteType g)
    (an : AnalyticOnNhd ℂ g univ) (v l r : V) (nv : g v ≠ 0) :
    LocallyBoundedCount (diskCount g v l r) := by
  intro D t
  obtain ⟨B,h⟩ := ht.shifted_count an v nv (‖l‖ + D * ‖r‖) (Real.exp_pos t)
  refine ⟨B,fun z hz => h (l + z • r) ((norm_add_le _ _).trans ?_)⟩
  rw [norm_smul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

/-- A diffuse family of slopes on which all the jumps can be covered. -/
def AngularCovering (N : ℂ → ℝ → ℝ) : Prop :=
  ∃ (μ : Measure ℂ) (D ε : ℝ) (c : ℕ) (C ρ : ℝ), IsProbabilityMeasure μ ∧
    NullSingletonClass μ ∧ (∀ᵐ z ∂μ, ‖z‖ ≤ D) ∧ 0 < ε ∧ 0 < c ∧ 0 ≤ C ∧
    0 < ρ ∧ BandSchedule N μ ε c C ρ

theorem no_angular_covering {N : ℂ → ℝ → ℝ} (bd : LocallyBoundedCount N)
    (test : ProjectiveTests N) : ¬ AngularCovering N := by
  obtain ⟨P⟩ := test.model
  rintro ⟨μ,D,ε,c,C,ρ,prob,atoms,bounded,he,hc,hC,hρ,sched⟩
  have fin := finite_radial (fun _ => Set.univ) P.ν P.a (radialCount P.ν P.a ε)
    he P.mass hc hC hρ (P.control bd he bounded sched) (by
      refine Eventually.of_forall fun x _ => Frequently.of_forall fun j => ?_
      obtain ⟨k,cross⟩ := P.uniform_crossing bd he ‖x‖ j
      exact radialCount_crosses _ _ _ _ _ ⟨k,cross x le_rfl⟩)
  obtain ⟨_,h⟩ := fin.exists
  exact Set.infinite_univ h

theorem FiniteType.large_chart {g : V → ℂ} (ht : FiniteType g)
    (an : AnalyticOnNhd ℂ g univ) (v l r : V) (nv : g v ≠ 0)
    (inf : ∃ z : ℂ, {t : ℂ | g (v + t • (l + z • r)) = 0}.Infinite) :
    ∀ i : ℕ, ∃ z s, (i:ℝ)+1 ≤ diskCount g v l r z s := by
  obtain ⟨z,hz⟩ := inf
  have ray : Ray (chartRay g v l r z) := ht.shifted_ray an v (l + z • r) nv
  have infinite : {t : ℂ | chartRay g v l r z t = 0}.Infinite := by
    refine hz.mono ?_
    intro t h
    change g (v + t • (l + z • r)) = 0 at h
    change chartRay g v l r z t = 0
    rw [chartRay,h,zero_div]
  exact fun i => ⟨z,ray.unbounded_count infinite i⟩

/-- The bound is uniform both in the complex slope and in the
radius. No single line of unbounded count has to be chosen. -/
theorem FiniteType.bounded_counts {g : V → ℂ} (ht : FiniteType g)
    (an : AnalyticOnNhd ℂ g univ) (v l r : V) (nv : g v ≠ 0)
    (cover : AngularCovering (diskCount g v l r)) :
    ∃ k : ℕ, ∀ z s, diskCount g v l r z s < (k:ℝ)+1 := by
  by_contra! h
  exact no_angular_covering (ht.local_count an v l r nv)
    (ht.reciprocal_products an v l r nv h).tests cover

/-- A single direction with infinitely many zeros forces infinitely
many along every complex slope outside a countable set. For each
fixed bound on the total multiplicity, the exception set is finite. -/
theorem FiniteType.exceptional_slopes {g : V → ℂ} (ht : FiniteType g)
    (an : AnalyticOnNhd ℂ g univ) (v l r : V) (nv : g v ≠ 0)
    (inf : ∃ z : ℂ, {t : ℂ | g (v + t • (l + z • r)) = 0}.Infinite) :
    (∀ i : ℕ, {z | ∀ s, diskCount g v l r z s < (i:ℝ)+1}.Finite) ∧
    {z : ℂ | {t : ℂ | g (v + t • (l + z • r)) = 0}.Finite}.Countable := by
  have prod : ReciprocalProducts (diskCount g v l r) :=
    ht.reciprocal_products an v l r nv (ht.large_chart an v l r nv inf)
  refine ⟨prod.finite_small,?_⟩
  apply (countable_iUnion (fun i : ℕ => (prod.finite_small i).countable)).mono
  intro z hz
  have ray : Ray (chartRay g v l r z) := ht.shifted_ray an v (l + z • r) nv
  obtain ⟨R,bd⟩ := hz.isCompact.exists_bound_of_continuousOn (continuous_id.continuousOn)
  obtain ⟨D,mem,_⟩ := ray.occurrences R
  apply mem_iUnion.mpr
  refine ⟨D.card, fun s => ?_⟩
  obtain ⟨S,_,eq⟩ := ray.occurrences (Real.exp s)
  have incl : S ⊆ D := by
    intro x _
    apply (mem x).mpr
    apply bd x.1
    by_contra h
    have pos : 0 < mult (chartRay g v l r z) x.1 := x.2.pos
    have nz : chartRay g v l r z x.1 ≠ 0 := div_ne_zero h nv
    rw [ray.mult_eq,analyticOrderAt_eq_zero.mpr (Or.inr nz)] at pos
    simp at pos
  change (closedCount (chartRay g v l r z) (Real.exp s) : ℝ) < (D.card:ℝ)+1
  rw [← eq, Int.cast_natCast]
  exact (Nat.cast_le.mpr (Finset.card_le_card incl)).trans_lt (lt_add_one _)

theorem sparse_chart_infinite {g : V → ℂ} {b : C(E,ℝ)} {v l r : V}
    (real : bar v = v) (rare : SparseFiniteRays g b v)
    (span : ∀ i ∈ horizontal b, ∃ s t : ℂ, i = s • l + t • r)
    (dirs : ∀ t : ℝ, ∃ u ∈ (directions (summand b))ᗮ, l + (t : ℂ) • r = axis u) :
    ∃ z : ℂ, {t : ℂ | g (v + t • (l + z • r)) = 0}.Infinite := by
  let L := Complex.reCLM.comp v
  let y := (InnerProductSpace.toDual ℝ E).symm L
  have eq : v = axis y := by
    ext1 x
    change v x = (⟪(InnerProductSpace.toDual ℝ E).symm L,x⟫ : ℂ)
    rw [InnerProductSpace.toDual_symm_apply]
    exact (real_form real x).symm
  have small := (rare y l r eq span).preimage (f := Complex.ofReal)
    Complex.ofReal_injective
  obtain ⟨t,ht⟩ := (small.ae_notMem volume).exists
  exact ⟨(t:ℂ),fun fin => ht ⟨dirs t,fin⟩⟩

end Matheron.Liu
