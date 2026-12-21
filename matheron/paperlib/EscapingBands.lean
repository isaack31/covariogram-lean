import LocalBands
import SelectedSix

/-! A failure of the local test forces zeros at unbounded radii.
The same real shifts work simultaneously for all charts and all patches. -/
open Set MeasureTheory Metric Filter Matheron.Contact
open scoped Topology
noncomputable section
namespace Matheron.Liu

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "V" => (E →L[ℝ] ℂ)


theorem LocalBands.recenter {g : V → ℂ} {b : C(E,ℝ)}
    (h : LocalBands g b) (p : E) :
    LocalBands (recentered g p) b := by
  filter_upwards [h] with v H real rare
  have sp : SparseFiniteRays g b v := by
    simpa only [SparseFiniteRays,recentered,mul_eq_zero,Complex.exp_ne_zero,or_false] using rare
  obtain ⟨l,r,span,dirs,X,m,o,bor,μ,fin,P,K,R,ε,s₀,hk,hr,pe,sm,free⟩ := H real sp
  refine ⟨l,r,span,dirs,X,m,o,bor,μ,fin,P,K,R,ε,s₀,hk,hr,pe,sm,?_⟩
  intro y hy s hs good t ht z hz w hw
  exact mul_ne_zero (free y hy s hs good t ht z hz w hw) (Complex.exp_ne_zero _)

/-- All choices of chart, patch and scale constants come after the shifts.
The small complex perturbation is in the ambient dual, before dividing by w. -/
def BandEscape (g : V → ℂ) (b : C(E,ℝ)) : Prop :=
  ∃ v : ℕ → V, Tendsto v atTop (𝓝 0) ∧ (∀ j, bar (v j) = v j) ∧
    (∀ j, SparseFiniteRays g b (v j)) ∧
    ∀ l r : V, (∀ i ∈ horizontal b, ∃ s t : ℂ, i = s • l + t • r) →
      (∀ t : ℝ, ∃ u ∈ (directions (summand b))ᗮ, l + (t : ℂ) • r = axis u) →
      ∀ {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
        {μ : Measure X} [IsFiniteMeasure μ] (P : AngularPatch μ) {K R : ℝ},
      max 131072 (Real.exp 1) ≤ K → 2 ≤ R →
      ∃ (y : ℕ → X) (s t : ℕ → ℝ) (w δ : ℕ → ℂ),
        Tendsto δ atTop (𝓝 0) ∧ Tendsto (fun j => ‖w j‖) atTop atTop ∧
        ∀ j, y j ∈ P.F ∧ (j : ℝ) ≤ s j ∧ GoodScale μ K R (y j) (s j) ∧
          |t j - s j| ≤ 1 ∧ w j ∈ sphere (0 : ℂ) (Real.exp (t j)) ∧
          g (w j • (l + (P.x (y j) : ℂ) • r) + v j + δ j • r) = 0

/-- Express a change of slope as a bounded displacement in the dual. -/
theorem angular_offset {l r v : V} {x z w : ℂ} {ε t : ℝ}
    (hz : z ∈ closedBall x (radiusAt ε t)) (hw : w ∈ sphere (0 : ℂ) (Real.exp t)) :
    ∃ δ : ℂ, ‖δ‖ ≤ ε ∧ v + w • (l + z • r) = w • (l + x • r) + v + δ • r := by
  let δ := w * (z - x)
  have bd : ‖δ‖ ≤ ε := by
    unfold δ
    rw [norm_mul,mem_sphere_zero_iff_norm.mp hw,← dist_eq_norm]
    refine (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) (Real.exp_pos _).le).trans ?_
    unfold radiusAt
    rw [mul_left_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  refine ⟨δ,bd,?_⟩
  ext1 a
  simp only [δ,add_apply,smul_apply,smul_eq_mul]
  ring

theorem radii_atTop {s t : ℕ → ℝ} {w : ℕ → ℂ} (hs : ∀ j : ℕ, (j:ℝ) ≤ s j)
    (ht : ∀ j, |t j - s j| ≤ 1) (hw : ∀ j, w j ∈ sphere (0:ℂ) (Real.exp (t j))) :
    Tendsto (fun j => ‖w j‖) atTop atTop := by
  have large : Tendsto t atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (a+1))] with j hj
    change a + 1 ≤ (j : ℝ) at hj
    linarith [(abs_le.mp (ht j)).1,hs j]
  exact (Real.tendsto_exp_atTop.comp large).congr
    (fun j => (mem_sphere_zero_iff_norm.mp (hw j)).symm)

theorem shifts_of_not_localBands {g : V → ℂ} {b : C(E,ℝ)}
    (fail : ¬ LocalBands g b) :
    ∃ v : ℕ → V, Tendsto v atTop (𝓝 0) ∧ (∀ j, bar (v j) = v j) ∧
      (∀ j, SparseFiniteRays g b (v j)) ∧
      ∀ j, ∀ l r : V, (∀ i ∈ horizontal b, ∃ s t : ℂ, i = s • l + t • r) →
        (∀ t : ℝ, ∃ u ∈ (directions (summand b))ᗮ, l + (t : ℂ) • r = axis u) →
        ¬ ClearPatch g (v j) l r := by
  let e (j : ℕ) := 1 / ((j : ℝ) + 1)
  have pe (j) : 0 < e j := by unfold e; positivity
  have bad (j : ℕ) : ∃ v : V, ‖v‖ ≤ e j ∧ bar v = v ∧ SparseFiniteRays g b v ∧
      ∀ l r : V, (∀ i ∈ horizontal b, ∃ s t : ℂ, i = s • l + t • r) →
        (∀ t : ℝ, ∃ u ∈ (directions (summand b))ᗮ, l + (t : ℂ) • r = axis u) →
        ¬ ClearPatch g v l r := by
    by_contra! h
    apply fail
    filter_upwards [closedBall_mem_nhds (0 : V) (pe j)] with v hv real rare
    exact h v (by simpa using hv) real rare
  choose v hv real rare never using bad
  exact ⟨v,squeeze_zero_norm' (.of_forall hv) tendsto_one_div_add_atTop_nhds_zero_nat,
    real,rare,never⟩

theorem bandEscape_of_not_localBands {g : V → ℂ} {b : C(E,ℝ)}
    (fail : ¬ LocalBands g b) : BandEscape g b := by
  obtain ⟨v,hv,real,rare,never⟩ := shifts_of_not_localBands fail
  refine ⟨v,hv,real,rare,?_⟩
  let e (j : ℕ) := 1 / ((j : ℝ) + 1)
  have pe (j) : 0 < e j := by unfold e; positivity
  intro l r span dirs X m o bor μ fin P K R hk hr
  have zeros (j : ℕ) : ∃ y ∈ P.F, ∃ s : ℝ, (j : ℝ) ≤ s ∧ GoodScale μ K R y s ∧
      ∃ t : ℝ, |t-s| ≤ 1 ∧ ∃ w ∈ sphere (0 : ℂ) (Real.exp t),
        ∃ δ : ℂ, ‖δ‖ ≤ e j ∧ g (w • (l + (P.x y : ℂ) • r) + v j + δ • r) = 0 := by
    by_contra! h
    have small : e j ≤ 1 := (div_le_one (by positivity : 0 < (j : ℝ)+1)).mpr (by simp)
    apply never j l r span dirs
    refine ⟨X,m,o,bor,μ,fin,P,K,R,e j,(j : ℝ),hk,hr,pe j,small,?_⟩
    intro y hy s hs good t ht z hz w hw
    obtain ⟨δ,bd,eq⟩ := angular_offset (l := l) (r := r) (v := v j) hz hw
    rw [eq]
    exact h y hy s hs good t ht w hw δ bd
  choose y hy s hs good t ht w hw δ bd hz using zeros
  refine ⟨y,s,t,w,δ,squeeze_zero_norm' (.of_forall bd)
    tendsto_one_div_add_atTop_nhds_zero_nat,radii_atTop hs ht hw,fun j => ⟨hy j,hs j,good j,ht j,hw j,hz j⟩⟩

theorem bandEscape_iff {g : V → ℂ} {b : C(E,ℝ)}
    (ht : FiniteType g) (an : AnalyticOnNhd ℂ g univ)
    (unit : g 0 ≠ 0) : BandEscape g b ↔ ¬ LocalBands g b := by
  refine ⟨?_,bandEscape_of_not_localBands⟩
  rintro ⟨v,hv,real,rare,_⟩ bands
  obtain ⟨j,h⟩ := (hv.eventually (bands.input ht an unit)).exists
  exact (h (real j) (rare j)).not_sparse (rare j)

end Matheron.Liu
