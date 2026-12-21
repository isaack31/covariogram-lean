import TurnBox
import MovingZeros

/-! Rouché propagates the count of one factor across a crossing box.
The unique zero depends continuously on the parameter by compactness.
Only the product needs a conjugation symmetry. -/
open Set Filter Metric Matheron.Liu
open scoped Topology Classical ComplexConjugate
noncomputable section
namespace Matheron.DoubleTilt.Turn

def count (f : ℂ → ℂ) (R : ℝ) :=
  ∑ᶠ u ∈ ball (0:ℂ) R, analyticOrderNatAt f u

variable {F G : ℂ → ℂ → ℂ} {r R : ℝ}

variable {f g : ℂ → ℂ}

private theorem finite_order (an : Differentiable ℂ f) (pos : 0 < R)
    (free : ∀ u ∈ sphere (0:ℂ) R, f u ≠ 0) (z : ℂ) : analyticOrderAt f z ≠ ⊤ := by
  have hol := Complex.analyticOnNhd_univ_iff_differentiable.mpr an
  have nz := free (R:ℂ) (by simp [abs_of_pos pos])
  exact hol.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ (R:ℂ)) (mem_univ z) (by simp [analyticOrderAt_eq_zero.mpr (Or.inr nz)])

theorem count_on {T : Finset ℂ} (cover : ∀ z ∈ closedBall (0:ℂ) R, f z = 0 → z ∈ T)
    (sub : (↑T : Set ℂ) ⊆ ball (0:ℂ) R) :
    count f R = ∑ z ∈ T, analyticOrderNatAt f z := by
  refine finsum_mem_eq_sum_of_subset _ ?_ sub
  rintro u ⟨hu,live⟩
  apply cover u (ball_subset_closedBall hu)
  by_contra no
  exact live (by simp [analyticOrderNatAt,analyticOrderAt_eq_zero.mpr (Or.inr no)])

theorem roots (an : Differentiable ℂ f) (pos : 0 < R)
    (free : ∀ u ∈ sphere (0:ℂ) R, f u ≠ 0) :
    ∃ T : Finset ℂ, (∀ z, z ∈ T ↔ z ∈ closedBall (0:ℂ) R ∧ f z = 0) ∧
      (↑T : Set ℂ) ⊆ ball (0:ℂ) R ∧ (∀ z ∈ T, analyticOrderNatAt f z ≠ 0) ∧
      count f R = ∑ z ∈ T, analyticOrderNatAt f z := by
  let S := {u | u ∈ closedBall (0:ℂ) R ∧ f u = 0}
  have order (z : ℂ) (hz : z ∈ S) : analyticOrderNatAt f z ≠ 0 := by
    have fin := finite_order an pos free z
    have ne : analyticOrderAt f z ≠ 0 := by
      simp [analyticOrderAt_eq_zero,an.analyticAt z,hz.2]
    simp [analyticOrderNatAt,fin,ne]
  have finite : S.Finite := by
    have h : AnalyticOnNhd ℂ f (closedBall 0 R) := fun z _ => an.analyticAt z
    apply ((MeromorphicOn.divisor f _).finiteSupport (isCompact_closedBall (0:ℂ) R)).subset
    intro z hz
    change MeromorphicOn.divisor f (closedBall 0 R) z ≠ 0
    rw [h.meromorphicOn.divisor_eq_analyticOrderNatAt (an.analyticAt z) hz.1]
    exact_mod_cast order z hz
  have sub : (↑finite.toFinset : Set ℂ) ⊆ ball (0:ℂ) R := by
    intro u hu
    obtain ⟨mem,hit⟩ := finite.mem_toFinset.mp hu
    exact lt_of_le_of_ne (mem_closedBall.mp mem) fun e => free u (mem_sphere.mpr e) hit
  exact ⟨_,fun _ => finite.mem_toFinset,sub,fun z hz => order z (finite.mem_toFinset.mp hz),
    count_on (fun _ hz eq => finite.mem_toFinset.mpr ⟨hz,eq⟩) sub⟩

theorem count_mul (df : Differentiable ℂ f) (dg : Differentiable ℂ g) (pos : 0 < R)
    (free : ∀ u ∈ sphere (0:ℂ) R, f u * g u ≠ 0) :
    count (f*g) R = count f R + count g R := by
  obtain ⟨T,mem,sub,_,sum⟩ := roots (df.mul dg) pos free
  have a := finite_order df pos (fun u hu e => free u hu (mul_eq_zero_of_left e _))
  have b := finite_order dg pos (fun u hu e => free u hu (mul_eq_zero_of_right _ e))
  rw [sum, count_on (f := f) (fun u h e => (mem u).mpr ⟨h,mul_eq_zero_of_left e _⟩) sub,
    count_on (f := g) (fun u h e => (mem u).mpr ⟨h,mul_eq_zero_of_right _ e⟩) sub,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ =>
    analyticOrderNatAt_mul (df.analyticAt z) (dg.analyticAt z) (a z) (b z)

theorem no_root (an : Differentiable ℂ f) (pos : 0 < R)
    (free : ∀ u ∈ sphere (0:ℂ) R, f u ≠ 0) (zero : count f R = 0)
    (z : ℂ) (hz : z ∈ closedBall (0:ℂ) R) : f z ≠ 0 := by
  obtain ⟨T,mem,_,order,sum⟩ := roots an pos free
  intro hit
  have h := (mem z).mpr ⟨hz,hit⟩
  exact order z h ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
    (sum.symm.trans zero) z h)

theorem unique_in_disk (an : Differentiable ℂ f) (pos : 0 < R)
    (free : ∀ u ∈ sphere (0:ℂ) R, f u ≠ 0) (one : count f R = 1) :
    ∃! u, u ∈ closedBall (0:ℂ) R ∧ f u = 0 := by
  obtain ⟨T,mem,_,order,total⟩ := roots an pos free
  have sum := total.symm.trans one
  obtain ⟨x,hx⟩ := Finset.nonempty_of_sum_ne_zero (show
    ∑ u ∈ T, analyticOrderNatAt f u ≠ 0 by rw [sum]; decide)
  refine ⟨x,(mem x).mp hx,fun y hy => ?_⟩
  by_contra ne
  have sub : ({y,x} : Finset ℂ) ⊆ T := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|e
    · exact (mem _).mpr hy
    rwa [Finset.mem_singleton.mp e]
  have h := Finset.sum_le_sum_of_subset (f := analyticOrderNatAt f) sub
  rw [sum,Finset.sum_pair ne] at h
  have xnz := order x hx
  have ynz := order y ((mem y).mpr hy)
  omega

theorem count_connected {K : Set ℂ} (conn : IsPreconnected K)
    (ct : Continuous (Function.uncurry F)) (an : ∀ v, Differentiable ℂ (F v))
    (free : ∀ v ∈ K, ∀ u ∈ sphere (0:ℂ) R, F v u ≠ 0)
    {v w : ℂ} (hv : v ∈ K) (hw : w ∈ K) : count (F v) R = count (F w) R := by
  apply conn.constant (f := fun z => count (F z) R) _ hv hw
  intro x hx
  have near : ∀ᶠ y in 𝓝 x, ∀ u ∈ sphere (0:ℂ) R, ‖F x u - F y u‖ < ‖F x u‖ := by
    apply tube_eventually (isCompact_sphere _ _)
      (p := fun p => ‖F x p.2 - F p.1 p.2‖ < ‖F x p.2‖)
    intro u hu
    have c := ct.comp (continuous_const.prodMk continuous_snd :
        Continuous (fun p : ℂ × ℂ => (x,p.2)))
    exact (isOpen_lt (c.sub ct).norm c.norm).mem_nhds
      (by simpa [Function.comp_def,Function.uncurry] using norm_pos_iff.mpr (free x hx u hu))
  have cont : ContinuousAt (fun z => count (F z) R) x := by
    apply tendsto_const_nhds.congr'
    filter_upwards [near] with y hy
    exact TauCeti.rouche (fun z _ => (an x).analyticAt z) (fun z _ => (an y).analyticAt z) hy
  exact cont.continuousWithinAt

theorem count_eq (hr : 0 < r) (ct : Continuous (Function.uncurry F))
    (an : ∀ v, Differentiable ℂ (F v))
    (free : ∀ v ∈ closedBall (0:ℂ) r, ∀ u ∈ sphere (0:ℂ) R, F v u ≠ 0)
    (v : ℂ) (hv : v ∈ closedBall 0 r) : count (F v) R = count (F r) R := by
  exact count_connected (convex_closedBall (0:ℂ) r).isPreconnected ct an free hv
    (by simp [mem_closedBall,abs_of_pos hr])

/-- A single count at the positive real endpoint suffices. -/
theorem branch (hr : 0 < r) (pos : 0 < R) (ct : Continuous (Function.uncurry F))
    (an : ∀ v, Differentiable ℂ (F v))
    (free : ∀ v ∈ closedBall (0:ℂ) r, ∀ u ∈ sphere (0:ℂ) R, F v u ≠ 0)
    (start : count (F r) R = 1) :
    ∃ a : ℂ → ℂ, ContinuousOn a (closedBall 0 r) ∧
      ∀ v ∈ closedBall (0:ℂ) r, a v ∈ closedBall (0:ℂ) R ∧ F v (a v) = 0 ∧
        ∀ u ∈ closedBall (0:ℂ) R, F v u = 0 → u = a v := by
  let D := closedBall (0:ℂ) r
  let K := closedBall (0:ℂ) R
  have all (v) (hv : v ∈ D) : count (F v) R = 1 := by
    exact (count_eq hr ct an free v hv).trans start
  have sel (v : ℂ) : ∃ z, v ∈ D → z ∈ K ∧ F v z = 0 ∧ ∀ u ∈ K, F v u = 0 → u = z := by
    by_cases h : v ∈ D
    · obtain ⟨z,⟨mem,hit⟩,un⟩ := unique_in_disk (an v) pos (free v h) (all v h)
      exact ⟨z,fun _ => ⟨mem,hit,fun u hu e => un u ⟨hu,e⟩⟩⟩
    exact ⟨0,fun hv => (h hv).elim⟩
  choose a pick using sel
  refine ⟨a,?_,pick⟩
  intro v hv
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have compact : IsCompact (K \ ball (a v) ε) := (isCompact_closedBall _ _).diff isOpen_ball
  have near : ∀ᶠ y in 𝓝 v, ∀ z ∈ K \ ball (a v) ε, F y z ≠ 0 := by
    apply tube_eventually compact (p := fun p => F p.1 p.2 ≠ 0)
    intro z hz
    exact (isOpen_ne_fun ct continuous_const).mem_nhds fun eq =>
      hz.2 (by rw [(pick v hv).2.2 z hz.1 eq]; exact mem_ball_self hε)
  filter_upwards [self_mem_nhdsWithin,near.filter_mono nhdsWithin_le_nhds] with y hy miss
  by_contra out
  exact miss _ ⟨(pick y hy).1,out⟩ (pick y hy).2.1

end Matheron.DoubleTilt.Turn
