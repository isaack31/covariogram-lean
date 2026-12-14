import CommonGerm
import LogProduct

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

/-! Formal reconstruction needs polynomial interpolation only of the
power sums of the *common* zeros, in degrees two and higher. It does
not assume a convergent series, a joint germ, or any growth estimates. -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => E →L[ℝ] ℂ
local notation "P" => FormalMultilinearSeries ℂ (E →L[ℝ] ℂ) ℂ
variable {p : FormalMultilinearSeries ℂ (E →L[ℝ] ℂ) ℂ}

theorem along_comp (e : FormalMultilinearSeries ℂ ℂ ℂ) (p : P) (v : V) :
    (e.comp p).compContinuousLinearMap (along v) =
      e.comp (p.compContinuousLinearMap (along v)) := by
  funext n
  apply ContinuousMultilinearMap.ext
  intro x
  simp only [FormalMultilinearSeries.comp, FormalMultilinearSeries.compContinuousLinearMap_apply,
    sum_apply, FormalMultilinearSeries.compAlongComposition_apply,
    FormalMultilinearSeries.compContinuousLinearMap_applyComposition]

/-- On one line, logarithmic coefficients are negative reciprocal
power sums divided by their degrees. -/
def LogMoments (p : P) (v : V) (m : ℂ → ℕ) : Prop :=
  term p 0 v = 0 ∧ term p 1 v = 0 ∧
  ∀ n : ℕ, term p (n+2) v = -(powerMoment m (n+2) / ((n+2 : ℕ) : ℂ))

theorem LogMoments.series {v : V} {m : ℂ → ℕ} (h : LogMoments p v m)
    (sq : SquareSum m) (small : ∀ᶠ t : ℂ in 𝓝 0, Small m t) :
    HasFPowerSeriesAt (logProduct m) (p.compContinuousLinearMap (along v)) 0 := by
  rw [hasFPowerSeriesAt_iff']
  filter_upwards [small] with t ht
  simp only [sub_zero, along_coeff, smul_eq_mul]
  rw [← hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    h.1, h.2.1, mul_zero, add_zero, sub_zero, h.2.2]
  exact sq.log_series ht

theorem series_exp {e : FormalMultilinearSeries ℂ ℂ ℂ}
    {v : V} {f g : ℂ → ℂ} (he : HasFPowerSeriesAt Complex.exp e 0)
    (hf : HasFPowerSeriesAt f (p.compContinuousLinearMap (along v)) 0)
    (z : f 0 = 0) (agree : ∀ᶠ t : ℂ in 𝓝 0, Complex.exp (f t) = g t) :
    Matches (e.comp p) v g := by
  have e0 : HasFPowerSeriesAt Complex.exp e (f 0) := by rwa [z]
  apply along_matches
  rw [along_comp]
  exact (e0.comp hf).congr agree

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}

/-- The remaining interpolation problem. A formal multilinear series here
is simply one multilinear form per degree, with no bound on its norm. -/
def CommonMoments (K L : Set E) : Prop :=
  ∃ (S : Set V) (p : P), Generic S ∧
    ∀ v ∈ S, LogMoments p v (common (ray K v) (ray L v))

theorem centered_zero (hK : Body K) : centeredTransform K 0 = 1 := by
  have e := ray_zero hK (0 : V)
  have zero : (0:ℂ) • (0 : V) = 0 := by ext x; simp
  rw [ray, zero] at e
  rw [centeredTransform, e]
  simp

theorem CommonMoments.interpolate (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (h : CommonMoments K L) :
    ∃ p q : FormalMultilinearSeries ℂ (E →L[ℝ] ℂ) ℂ, Interpolates K L p q := by
  obtain ⟨S, p, gen, matchPower⟩ := h
  let T := centeredTransform K
  have t0 : T 0 = 1 := centered_zero hK
  have ht : AnalyticAt ℂ T 0 := centered_entire hK 0 (mem_univ _)
  obtain ⟨d,hd⟩ := ht.clog (by rw [t0]; exact Complex.one_mem_slitPlane)
  obtain ⟨e,he⟩ := (Complex.differentiable_exp.analyticAt 0)
  refine ⟨e.comp p, e.comp (d-p), gen.interpolate hK hL ?_⟩
  intro v hv
  let m := common (ray K v) (ray L v)
  have hf := ray_valid hK v
  have hs : SquareSum m := hf.common_sum _
  have small := hf.small (m := m) (fun _ => min_le_left _ _)
  have lp := (matchPower v hv).series hs small
  have z : logProduct m 0 = 0 := by simp [logProduct]
  have expEq : ∀ᶠ t : ℂ in 𝓝 0, Complex.exp (logProduct m t) = first K L v t :=
    small.mono fun _ h' => hs.exp_logProduct h'
  refine ⟨series_exp he lp z expEq, ?_⟩
  have a : HasFPowerSeriesAt (fun x => Complex.log (T x)) d (along v 0) := by
    rw [map_zero]
    exact hd
  let G := fun t => Complex.log (T (along v t)) - logProduct m t
  have b : HasFPowerSeriesAt G ((d-p).compContinuousLinearMap (along v)) 0 := by
    have r := a.compContinuousLinearMap.sub lp
    exact r
  have gz : G 0 = 0 := by simp [G, z, t0]
  have nz : ∀ᶠ t : ℂ in 𝓝 0, T (along v t) ≠ 0 := by
    have l : ContinuousAt (fun t => T (along v t)) 0 :=
      (show ContinuousAt T (along v 0) by rw [map_zero]; exact ht.continuousAt).comp
        (along v).continuous.continuousAt
    exact l.eventually (isOpen_ne.mem_nhds (by simp [t0]))
  refine series_exp he b gz ?_
  filter_upwards [expEq,nz] with t ht' hn
  unfold G
  rw [Complex.exp_sub, Complex.exp_log hn]
  change centeredTransform K (t • v) / Complex.exp (logProduct m t) = _
  rw [centered_line hK hL eq, ← ht', mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

theorem CommonMoments.factorization (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (h : CommonMoments K L) :
    ∃ A B, Factorization K L A B := by
  obtain ⟨p,q,jets⟩ := h.interpolate hK hL eq
  exact ⟨_,_,jets.factorization hK hL eq⟩

end Matheron.Liu
