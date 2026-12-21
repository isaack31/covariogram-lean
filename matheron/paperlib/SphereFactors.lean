import UnitRotation
import FlatSections

/-! For the section problem one bounded positive half-ray suffices.
Only the transform of the centred body must satisfy the geometric
zero conditions. The factors need not be real or even. -/
open Set MeasureTheory Filter Metric Matheron.Liu Matheron.FourRays
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.DoubleTilt

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "V" => (X →L[ℝ] ℂ)
variable {h : Seminorm ℝ X} {S : Set X} {A : V → ℂ}

def fourierAxis (w : X) : V := ((Real.pi:ℂ) * Complex.I) • axis w

private theorem axis_zero (w : X) : (0:ℂ) • fourierAxis w = 0 := by
  ext1 u
  exact zero_mul (fourierAxis w u)

def radialValue (A : V → ℂ) (w : X) (z : ℂ) := A (z • fourierAxis w)

/-- The set Λ is the phase group divided by π. -/
def SeparatedPhases (S : Set X) (h : Seminorm ℝ X) : Prop :=
  (∀ w, w ≠ 0 → 0 < h w) ∧
  (∀ w, h w = 1 → ∀ z, radialValue (exponentialTransform S) w z = 0 → (z.re:ℂ) = z) ∧
  ∃ Λ : Set X, (∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → 2 ≤ h (x-y)) ∧
    ∀ w, h w = 1 → ∀ n : ℕ, radialValue (exponentialTransform S) w n = 0 → (n:ℝ) • w ∈ Λ

def PositiveCut (h : Seminorm ℝ X) (A : V → ℂ) : Prop :=
  ∃ w, h w = 1 ∧ ∃ N : ℝ, ∀ t : ℝ, N ≤ t → radialValue A w t ≠ 0

/-- Uniform two-sided bound for a divisor of the actual area transform.
The only assumption on A apart from analyticity and zero inclusion is
the absence of sufficiently large positive zeros in a single direction. -/
theorem SeparatedPhases.rotate (phase : SeparatedPhases S h) (body : Body S)
    (an : AnalyticOnNhd ℂ A univ) (sub : ∀ v, A v = 0 → exponentialTransform S v = 0)
    (cut : PositiveCut h A) :
    ∃ N : ℕ, ∀ w, h w = 1 → ∀ z, radialValue A w z = 0 → ‖z‖ < N := by
  obtain ⟨pos,real,Λ,gap,grid⟩ := phase
  have data : PhaseSphere h Λ (radialValue A) := by
    refine ⟨pos,gap,fun w hw n e => grid w hw n (sub _ e),?_,?_⟩
    · intro w hw
      refine ⟨?_,?_,fun z hz => real w hw z (sub _ hz)⟩
      · exact fun z => ((an _ (mem_univ _)).differentiableAt.comp z
          (along (fourierAxis w)).differentiableAt)
      intro e
      unfold radialValue at e
      rw [axis_zero] at e
      have hz := sub 0 e
      simp [exponentialTransform,Complex.real_smul,(vol_pos body).ne'] at hz
    have ca : Continuous A := continuous_iff_continuousAt.mpr fun x =>
      (an x (mem_univ _)).continuousAt
    have cf : Continuous fourierAxis := by unfold fourierAxis; fun_prop
    exact ca.comp (continuous_snd.smul (cf.comp continuous_fst))
  have dim : 1 < Module.rank ℝ X := by
    apply Module.one_lt_rank_of_one_lt_finrank
    rw [finrank_euclideanSpace_fin]
    decide
  obtain ⟨x,hx,R,stop⟩ := cut
  obtain ⟨n,hn⟩ := exists_nat_gt (max R 0)
  have pn : 0 < n := Nat.cast_pos.mp ((le_max_right _ _).trans_lt hn)
  have bounded (z : ℂ) (hz : radialValue A x z = 0) : z.re < n := by
    by_contra! hi
    apply stop z.re ((le_max_left R 0).trans (hn.le.trans hi))
    rwa [(data.zeros x hx).real z hz]
  obtain ⟨N,all⟩ := data.uniform dim hx pn bounded
  refine ⟨N,fun w hw z hz => ?_⟩
  have neg : radialValue A (-w) (-z) = 0 := by
    simpa [radialValue,fourierAxis] using hz
  have low := all (-w) (by rwa [map_neg_eq_map]) (-z) neg
  rw [Complex.neg_re] at low
  rw [← (data.zeros w hw).real z hz,Complex.norm_real,Real.norm_eq_abs,abs_lt]
  exact ⟨neg_lt.mp low,all w hw z hz⟩

private theorem finite_axis {w : X} {N : ℕ}
    (an : AnalyticOnNhd ℂ A univ) (nz : A 0 ≠ 0)
    (bound : ∀ z, radialValue A w z = 0 → ‖z‖ < N) : {z : ℂ | A (z • axis w) = 0}.Finite := by
  let c : ℂ := (Real.pi:ℂ) * Complex.I
  have nc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have eq (z : ℂ) : radialValue A w (z/c) = A (z • axis w) := by
    unfold radialValue fourierAxis
    rw [smul_smul,div_mul_cancel₀ _ nc]
  have aa : AnalyticOnNhd ℂ (radialValue A w) univ :=
    fun z _ => (an _ (mem_univ _)).comp ((along (fourierAxis w)).analyticAt z)
  have zf : radialValue A w 0 ≠ 0 := by simpa only [radialValue,axis_zero] using nz
  rcases aa.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with zero|away
  · exact (zf (zero (mem_univ 0))).elim
  have disc : {z | radialValue A w z = 0}ᶜ ∈ codiscrete ℂ := away
  obtain ⟨cl,dis⟩ := compl_mem_codiscrete_iff.mp disc
  have fin := ((isCompact_closedBall (0:ℂ) N).inter_right cl).finite (dis.mono inter_subset_right)
  apply (fin.image (fun z => z*c)).subset
  intro z hz
  have rt : radialValue A w (z/c) = 0 := (eq z).trans hz
  exact ⟨z/c,⟨mem_closedBall_zero_iff.mpr (bound _ rt).le,rt⟩,div_mul_cancel₀ _ nc⟩

def PositiveFactor (S : Set X) : Prop :=
  ∃ h, SeparatedPhases S h ∧ ∀ A B : V → ℂ, AnalyticOnNhd ℂ A univ →
    AnalyticOnNhd ℂ B univ → (∀ v, exponentialTransform S v = A v * B v) →
      PositiveCut h A ∨ PositiveCut h B

theorem PositiveFactor.finite_rays (test : PositiveFactor S) (body : Body S) : FiniteRayFactor S := by
  obtain ⟨h,phase,one⟩ := test
  intro t A B aa ab eq x y nx ny
  obtain ⟨D,ad,prod,orig⟩ := remove_translation body.compact t aa eq
  have zf : exponentialTransform S 0 ≠ 0 := by
    simp [exponentialTransform,Complex.real_smul,(vol_pos body).ne']
  obtain ⟨u,ux,uy⟩ := common_axis nx ny
  have pu := phase.1 u (by rintro rfl; simp at ux)
  let w := (h u)⁻¹ • u
  have hw : h w = 1 := by
    unfold w
    rw [map_smul_eq_mul,Real.norm_of_nonneg (inv_nonneg.mpr pu.le),inv_mul_cancel₀ pu.ne']
  refine ⟨w,by rw [real_inner_smul_left]; exact mul_ne_zero (inv_ne_zero pu.ne') ux,
    by rw [real_inner_smul_left]; exact mul_ne_zero (inv_ne_zero pu.ne') uy,?_⟩
  rcases one D B ad ab prod with d|b
  · have sub : ∀ v, D v = 0 → exponentialTransform S v = 0 :=
      fun v e => by rw [prod,e,zero_mul]
    obtain ⟨_,upper⟩ := phase.rotate body ad sub d
    left
    apply (finite_axis ad (fun z => zf (sub 0 z)) (upper w hw)).subset
    exact fun z => orig _
  have sub : ∀ v, B v = 0 → exponentialTransform S v = 0 :=
    fun v e => by rw [prod,e,mul_zero]
  obtain ⟨_,upper⟩ := phase.rotate body ab sub b
  exact .inr (finite_axis ab (fun z => zf (sub 0 z)) (upper w hw))

def PolygonPositiveTest : Prop :=
  ∀ S : Set X, Body S → -S = S → FiniteHull S → ¬ FourHull S → PositiveFactor S

theorem PolygonPositiveTest.finite_rays (test : PolygonPositiveTest) : PolygonRayTest :=
  fun S b s h bad => (test S b s h bad).finite_rays b

end Matheron.DoubleTilt
