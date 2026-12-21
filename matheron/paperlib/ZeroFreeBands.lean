import JensenCounts

/-! A zero-free radial interval at the anchor fixes a single count.
At each endpoint only the corresponding disk of complex slopes needs
to be checked. The two disks generally have different radii. -/
open Set Filter Metric Matheron.Contact
open scoped Topology
noncomputable section
namespace Matheron.Liu

theorem Ray.count_eq_on_annulus {f : ℂ → ℂ} (h : Ray f) {a b : ℝ} (ab : a ≤ b)
    (free : ∀ t ∈ Icc a b, ∀ w ∈ sphere (0:ℂ) (Real.exp t), f w ≠ 0) :
    closedCount f (Real.exp a) = closedCount f (Real.exp b) := by
  obtain ⟨A,ma,ea⟩ := h.occurrences (Real.exp a)
  obtain ⟨B,mb,eb⟩ := h.occurrences (Real.exp b)
  have eq : A = B := by
    ext x
    rw [ma,mb]
    refine ⟨fun hx => hx.trans (Real.exp_le_exp.mpr ab),?_⟩
    intro hx
    by_contra! lo
    have pos := (Real.exp_pos _).trans lo
    have mem : Real.log ‖x.1‖ ∈ Icc a b :=
      ⟨(Real.le_log_iff_exp_le pos).mpr lo.le,(Real.log_le_iff_le_exp pos).mpr hx⟩
    have nz := free _ mem x.1 (by rw [Real.exp_log pos]; exact mem_sphere_zero_iff_norm.mpr rfl)
    have p : 0 < mult f x.1 := x.2.pos
    rw [h.mult_eq,analyticOrderAt_eq_zero.mpr (Or.inr nz)] at p
    simp at p
  rw [← ea,← eb,eq]

theorem same_count_at_anchor {F : ℂ → ℂ → ℂ}
    (ray : ∀ x, Ray (F x)) (cont : Continuous (Function.uncurry F))
    {y : ℂ} {r R : ℝ} (hr : 0 ≤ r)
    (free : ∀ z ∈ closedBall y r, ∀ w ∈ sphere (0:ℂ) R, F z w ≠ 0) :
    ∀ z ∈ closedBall y r, closedCount (F z) R = closedCount (F y) R := by
  have c : ContinuousOn (fun z => closedCount (F z) R) (closedBall y r) := by
    intro z hz
    have h : ContinuousAt (fun x => closedCount (F x) R) z :=
      tendsto_const_nhds.congr' ((closedCount_local ray cont z R (free z hz)).mono fun _ e => e.symm)
    exact h.continuousWithinAt
  exact fun z hz => (convex_closedBall y r).isPreconnected.constant c hz (mem_closedBall_self hr)

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "V" => (E →L[ℝ] ℂ)

theorem FiniteType.anchor_counts {g : V → ℂ} (ht : FiniteType g)
    (an : AnalyticOnNhd ℂ g univ) (v l r : V) (nv : g v ≠ 0)
    {ε : ℝ} (he : 0 < ε) (y : ℂ) {a b : ℝ} (ab : a ≤ b)
    (interval : ∀ t ∈ Icc a b, ∀ w ∈ sphere (0:ℂ) (Real.exp t),
      g (v + w • (l + y • r)) ≠ 0)
    (ends : ∀ t ∈ ({a,b} : Set ℝ), ∀ z ∈ closedBall y (radiusAt ε t),
      ∀ w ∈ sphere (0:ℂ) (Real.exp t), g (v + w • (l + z • r)) ≠ 0) :
    ∃ q, circleCount (diskCount g v l r) ε y a q ∧ circleCount (diskCount g v l r) ε y b q := by
  let F := chartRay g v l r
  have ray (z : ℂ) : Ray (F z) := ht.shifted_ray an v (l + z • r) nv
  have cont : Continuous (Function.uncurry F) := by
    have cg : Continuous g := continuous_iff_continuousAt.mpr fun x =>
      (an x (mem_univ _)).continuousAt
    unfold F Function.uncurry chartRay
    fun_prop
  have eq := (ray y).count_eq_on_annulus ab (fun t ht w hw => div_ne_zero (interval t ht w hw) nv)
  obtain ⟨D,_,e⟩ := (ray y).occurrences (Real.exp a)
  have edge (t : ℝ) (ht : t ∈ ({a,b} : Set ℝ)) (count : (D.card:ℤ) = closedCount (F y) (Real.exp t)) :
      circleCount (diskCount g v l r) ε y t D.card := by
    have pos : 0 ≤ radiusAt ε t := (mul_pos he (Real.exp_pos _)).le
    have h := same_count_at_anchor ray cont pos
      (fun z hz w hw => div_ne_zero (ends t ht z hz w hw) nv)
    refine Eventually.of_forall fun θ => ?_
    have exactCount := (h _ (sphere_subset_closedBall (circleMap_mem_sphere y pos θ))).trans count.symm
    change (closedCount (F _) (Real.exp t) : ℝ) = (D.card:ℝ)
    exact_mod_cast exactCount
  exact ⟨D.card,edge a (by simp) e,edge b (by simp) (e.trans eq)⟩

end Matheron.Liu
