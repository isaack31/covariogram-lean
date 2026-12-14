import LocalClusters

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open Complex InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
local notation "V" => E →L[ℝ] ℂ

variable {m : (E →L[ℝ] ℂ) → ℂ → ℕ} {k : ℕ} {b : ℂ}

def Dominated (K : Set E) (m : V → ℂ → ℕ) : Prop :=
  ∀ v a, m v a ≤ mult (ray K v) a

theorem Dominated.summable (h : Dominated K m) (hK : Body K) (hk : 2 ≤ k) (v : V) :
    Summable (fun a => (m v a : ℂ) * weight k a) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hk
  apply Summable.of_norm_bounded (common_summable hK K v j).norm
  intro a
  simp only [norm_mul, norm_natCast, weight, common, min_self]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h v a)) (norm_nonneg _)

theorem Dominated.uniform {X : Type} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {γ : X → V} (hg : Continuous γ) (h : Dominated K m) (hK : Body K)
    (hk : 2 ≤ k) (hb : ‖b‖ = 1) :
    TendstoUniformlyOn (fun (n : ℕ) x => traceCut (m (γ x)) k b (n+1))
      (fun x => (b * powerMoment (m (γ x)) k).re) atTop s := by
  obtain ⟨R,bd⟩ := hK.compact.exists_bound_of_continuousOn
    (f := fun x => x) continuous_id.continuousOn
  obtain ⟨D,u⟩ := hs.exists_bound_of_continuousOn hg.continuousOn
  let B := 2 * |R| * |D| / Real.log 2
  have hp : 0 ≤ B := by
    have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold B
    positivity
  have lim : Tendsto (fun n : ℕ => B * (loss k B + 4) / ((n:ℝ)+1)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_div_atTop _
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [lim.eventually (gt_mem_nhds he)] with n hn
  intro x hx
  have cnt : Counts (m (γ x)) B := ray_counts hK (abs_nonneg R)
    (fun z hz => (bd z hz).trans (le_abs_self R)) ((u x hx).trans (le_abs_self D)) (h _)
  have z := h (γ x) 0
  rw [(ray_valid hK (γ x)).mult_eq, analyticOrderAt_eq_zero.mpr
    (Or.inr (by rw [ray_zero hK]; norm_num))] at z
  exact (traceCut_estimate cnt (Nat.eq_zero_of_le_zero z) hp (by simp) hk hb
    (h.summable hK hk _)).trans_lt hn

theorem LocalClusters.continuous_moment (loc : LocalClusters m)
    (h : Dominated K m) (hK : Body K) (hk : 2 ≤ k) :
    Continuous (fun x => powerMoment (m x) k) := by
  let F := fun x => powerMoment (m x) k
  have ph (b : ℂ) (hb : ‖b‖ = 1) : Continuous (fun x => (b * F x).re) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have u := h.uniform (isCompact_closedBall x 1) continuous_id hK hk hb
    have c := u.continuousOn (Eventually.frequently (Eventually.of_forall fun n =>
      (continuous_iff_continuousAt.mpr fun y => (loc.test hk hb (T := n+1)
        (by simp) y).1).continuousOn))
    exact c.continuousAt (closedBall_mem_nhds x zero_lt_one)
  have r : Continuous (fun x => (F x).re) := by simpa using ph 1 (by simp)
  have i : Continuous (fun x => (F x).im) := by simpa [mul_re] using ph (-I) (by simp)
  simpa [F, Pi.add_def, Pi.mul_def, Function.comp_def] using (continuous_ofReal.comp r).add ((continuous_ofReal.comp i).mul
    (continuous_const (y := I)))

theorem LocalClusters.harmonic_moment (loc : LocalClusters m)
    (h : Dominated K m) (hK : Body K) (hk : 2 ≤ k)
    {γ : ℂ → V} (hg : Differentiable ℂ γ) (z : ℂ) :
    HarmonicAt (fun t => powerMoment (m (γ t)) k) z := by
  refine harmonic_of_phases (fun b hb => ⟨fun n x => traceCut (m (γ x)) k b (n+1),
    ?_, ?_, fun c => h.uniform (isCompact_closedBall c 1) hg.continuous hK hk hb⟩) z
  · intro n
    exact (continuous_iff_continuousAt.mpr fun y => (loc.test hk hb (T := n+1)
      (by simp) y).1).comp hg.continuous
  · exact fun n s => loc.subharmonic hk hb (by simp) hg s

end Matheron.Liu
