import GridRays
import JointCoefficients

/-! A single holomorphic germ for every direction of a tilted row.
The interpolation nodes are fixed before the transverse vector. -/
open Set MeasureTheory Filter Matheron.Contact Matheron.Boundary Matheron.Liu
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "Dual" => (X →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)

theorem fibreRatio_entire {K : Set E} (hK : Body K) (a : BaseContact K) :
    AnalyticOnNhd ℂ (fibreRatio K a.frame a.x) univ := by
  let f (y : Y) := a.frame.symm (a.x,y)
  have cf : Continuous f := a.frame.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have an := transform_image_entire (sec4_compact (hK.compact.image a.frame.continuous) a.x) cf
  intro v hv
  unfold fibreRatio
  simp only [div_eq_mul_inv]
  exact (an v hv).mul analyticAt_const

/-- The domain is the complex dual of the section plane. -/
def JointRayGerm (F : X → ℂ → ℂ) : Prop :=
  ∃ H : Dual → ℂ, AnalyticAt ℂ H 0 ∧ ∀ x : X, ∀ᶠ z : ℂ in 𝓝 0, H (z • Liu.axis x) = F x z

def pull (φ : E ≃L[ℝ] Coords) : Dual →L[ℂ] V :=
  letI : FiniteDimensional ℂ Dual := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  LinearMap.toContinuousLinearMap
    { toFun := fun u => u.comp ((ContinuousLinearMap.snd ℝ (X × X) X).comp φ.toContinuousLinearMap)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem pull_axis (φ : E ≃L[ℝ] Coords) (x : X) :
    pull φ (axis x) = axis (vertical φ x) := by
  ext1 y
  change (⟪x,(φ y).2⟫ : ℂ) = (⟪vertical φ x,y⟫ : ℂ)
  rw [vertical,ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem germ_coeff {P : X → ℂ → Polynomial ℂ} {A B : V → ℂ} {φ : E ≃L[ℝ] Coords} {i : V} {d : ℕ}
    (aa : AnalyticOnNhd ℂ A univ) (ab : AnalyticOnNhd ℂ B univ) (nz : B 0 ≠ 0)
    (deg : ∀ x z, (P x z).natDegree ≤ d)
    (eq : ∀ x (s z : ℂ), A (s • i + z • axis (vertical φ x)) = B (s • i + z • axis (vertical φ x)) * (P x z).eval s)
    (k : ℕ) : JointRayGerm (fun x z => (P x z).coeff k) := by
  classical
  have cb : Continuous B := continuous_iff_continuousAt.mpr fun x =>
    (ab x (mem_univ _)).continuousAt
  have zero (u : V) : (0 : ℂ) • u = 0 := zero_smul ℂ u
  have inf : {s : ℂ | B (s • i) ≠ 0}.Infinite := by
    have c : Continuous (fun s : ℂ => B (s • i)) := cb.comp (by fun_prop)
    exact infinite_of_mem_nhds 0 (c.continuousAt.eventually_ne
      (show B ((0 : ℂ) • i) ≠ 0 by rw [zero]; exact nz))
  obtain ⟨D,sub,card⟩ := inf.exists_subset_card_eq (d+1)
  let T (s : ℂ) (v : V) := s • i + v
  let b (s : ℂ) := (Lagrange.basis D id s).coeff k
  have live (s) (hs : s ∈ D) : B (T s 0) ≠ 0 := by
    simpa only [T,add_zero] using (show B (s • i) ≠ 0 from sub hs)
  let H (v : V) := ∑ s ∈ D, A (T s v) / B (T s v) * b s
  have ha : AnalyticAt ℂ H 0 := by
    unfold H
    apply Finset.analyticAt_fun_sum
    intro s hs
    have atT : AnalyticAt ℂ (T s) 0 := analyticAt_const.fun_add analyticAt_id
    exact (((aa _ (mem_univ _)).comp atT).div ((ab _ (mem_univ _)).comp atT)
      (live s hs)).mul analyticAt_const
  refine ⟨fun v => H (pull φ v),?_,?_⟩
  · have at0 : AnalyticAt ℂ H (pull φ 0) := by rw [map_zero]; exact ha
    exact at0.comp ((pull φ).analyticAt _)
  intro x
  have all : ∀ᶠ z : ℂ in 𝓝 0, ∀ s ∈ D, B (T s (z • axis (vertical φ x))) ≠ 0 := by
    refine (eventually_all_finset D).mpr ?_
    intro s hs
    have c : Continuous (fun z : ℂ => B (T s (z • axis (vertical φ x)))) := cb.comp (by unfold T; fun_prop)
    exact c.continuousAt.eventually_ne (by rw [zero]; exact live s hs)
  filter_upwards [all] with z hz
  rw [map_smul,pull_axis,coeff_samples card k (deg x z)]
  apply Finset.sum_congr rfl
  intro s hs
  unfold T b
  rw [eq,mul_div_cancel_left₀ _ (hz s hs)]

end Matheron.DoubleTilt
