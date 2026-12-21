import MovingZeros

/-! Rouché counts for the positive half of a real-rooted entire function.
The disk has diameter [0,n]. The scale π has been absorbed into the
function. No parity or growth bound on an individual factor is used. -/
open Set Metric Filter Matheron.Liu
open scoped Topology Classical
noncomputable section
namespace Matheron.DoubleTilt

def rayCount (f : ℂ → ℂ) (n : ℕ) : ℕ :=
  ∑ᶠ z ∈ ball (((n:ℝ)/2 : ℝ) : ℂ) ((n:ℝ)/2), analyticOrderNatAt f z

structure RealZeros (f : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ f
  origin : f 0 ≠ 0
  real : ∀ z, f z = 0 → (z.re:ℂ) = z

namespace RealZeros
variable {f : ℂ → ℂ} {n m : ℕ}

private def window (f : ℂ → ℂ) (n : ℕ) :=
  {z : ℂ | f z = 0 ∧ 0 < z.re ∧ z.re < n}

private theorem order (h : RealZeros f) {z : ℂ} (hz : f z = 0) :
    analyticOrderNatAt f z ≠ 0 := by
  have ha := Complex.analyticOnNhd_univ_iff_differentiable.mpr h.entire
  have fin := ha.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ 0) (mem_univ z) (by simp [analyticOrderAt_eq_zero.mpr (Or.inr h.origin)])
  have nz : analyticOrderAt f z ≠ 0 := by
    simp [analyticOrderAt_eq_zero,h.entire.analyticAt z,hz]
  simp [analyticOrderNatAt,fin,nz]

private theorem disk (h : RealZeros f) {z : ℂ} (hz : f z = 0) :
    z ∈ ball (((n:ℝ)/2 : ℝ) : ℂ) ((n:ℝ)/2) ↔ 0 < z.re ∧ z.re < n := by
  rw [mem_ball,dist_eq_norm,← h.real z hz,Complex.ofReal_re,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_lt]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

private theorem window_fin (h : RealZeros f) (n : ℕ) : (window f n).Finite := by
  let K := closedBall (((n:ℝ)/2 : ℝ) : ℂ) ((n:ℝ)/2)
  have ha : AnalyticOnNhd ℂ f K := fun z _ => h.entire.analyticAt z
  apply ((MeromorphicOn.divisor f K).finiteSupport (isCompact_closedBall _ _)).subset
  rintro z ⟨hz,mem⟩
  have cl : z ∈ K := ball_subset_closedBall ((h.disk hz).mpr mem)
  change MeromorphicOn.divisor f K z ≠ 0
  rw [ha.meromorphicOn.divisor_eq_analyticOrderNatAt (h.entire.analyticAt z) cl]
  exact_mod_cast h.order hz

private theorem count (h : RealZeros f) (n : ℕ) :
    rayCount f n = ∑ z ∈ (h.window_fin n).toFinset, analyticOrderNatAt f z := by
  apply finsum_mem_eq_sum_of_subset
  · rintro z ⟨hb,nz⟩
    have hz : f z = 0 := by
      by_contra ne
      exact nz (by simp [analyticOrderNatAt,analyticOrderAt_eq_zero.mpr (Or.inr ne)])
    exact (h.window_fin n).mem_toFinset.mpr ⟨hz,(h.disk hz).mp hb⟩
  intro z hz
  obtain ⟨e,mem⟩ := (h.window_fin n).mem_toFinset.mp hz
  exact (h.disk e).mpr mem

theorem mono (h : RealZeros f) : Monotone (rayCount f) := by
  intro n m le
  rw [h.count n,h.count m]
  apply Finset.sum_le_sum_of_subset
  intro z hz
  obtain ⟨e,p,b⟩ := (h.window_fin n).mem_toFinset.mp hz
  exact (h.window_fin m).mem_toFinset.mpr ⟨e,p,b.trans_le (Nat.cast_le.mpr le)⟩

theorem stable (h : RealZeros f) (bound : ∀ z, f z = 0 → z.re < n) (le : n ≤ m) :
    rayCount f n = rayCount f m := by
  rw [h.count n,h.count m]
  apply Finset.sum_congr _ fun _ _ => rfl
  ext z
  simp only [Set.Finite.mem_toFinset,window,mem_ofPred_eq]
  exact ⟨fun ⟨e,p,b⟩ => ⟨e,p,b.trans_le (Nat.cast_le.mpr le)⟩,
    fun ⟨e,p,_⟩ => ⟨e,p,bound z e⟩⟩

theorem bound (h : RealZeros f) (pos : 0 < n) (sat : ∀ m, rayCount f m ≤ rayCount f n)
    (z : ℂ) (hz : f z = 0) : z.re < n := by
  by_contra! hi
  obtain ⟨m,hm⟩ := exists_nat_gt z.re
  have nm : (n:ℝ) < m := hi.trans_lt hm
  let S := (h.window_fin n).toFinset
  have out : z ∉ S := fun e => hi.not_gt ((h.window_fin n).mem_toFinset.mp e).2.2
  have sub : insert z S ⊆ (h.window_fin m).toFinset := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | mem
    · exact (h.window_fin m).mem_toFinset.mpr ⟨hz,(Nat.cast_pos.mpr pos).trans_le hi,hm⟩
    obtain ⟨e,p,b⟩ := (h.window_fin n).mem_toFinset.mp mem
    exact (h.window_fin m).mem_toFinset.mpr ⟨e,p,b.trans nm⟩
  have add := Finset.sum_le_sum_of_subset (f := analyticOrderNatAt f) sub
  rw [Finset.sum_insert out,← h.count m] at add
  have le := add.trans (sat m)
  rw [h.count n] at le
  change analyticOrderNatAt f z + (∑ w ∈ S, analyticOrderNatAt f w) ≤
    ∑ w ∈ S, analyticOrderNatAt f w at le
  exact (h.order hz) (by omega)

private theorem free (h : RealZeros f) (hn : f n ≠ 0)
    (z : ℂ) (hz : z ∈ sphere (((n:ℝ)/2 : ℝ) : ℂ) ((n:ℝ)/2)) : f z ≠ 0 := by
  intro eq
  rw [mem_sphere,dist_eq_norm,← h.real z eq,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at hz
  rw [← h.real z eq] at eq
  rcases le_total (z.re - n/2) 0 with l|r
  · rw [abs_of_nonpos l] at hz
    rw [show z.re = 0 by linarith,Complex.ofReal_zero] at eq
    exact h.origin eq
  rw [abs_of_nonneg r] at hz
  rw [show z.re = n by linarith,Complex.ofReal_natCast] at eq
  exact hn eq

/-- If the count changes, the right endpoint is a zero somewhere
between the two parameters. The other endpoint is always zero-free. -/
theorem crossing {F : ℝ → ℂ → ℂ} (zeros : ∀ t, RealZeros (F t))
    (cont : Continuous (Function.uncurry F)) {a b : ℝ}
    (ne : rayCount (F a) n ≠ rayCount (F b) n) :
    ∃ t ∈ uIcc a b, F t n = 0 := by
  by_contra! none
  apply ne
  apply isPreconnected_uIcc.constant (f := fun t => rayCount (F t) n) _
    left_mem_uIcc right_mem_uIcc
  intro x hx
  let c : ℂ := (((n:ℝ)/2 : ℝ) : ℂ)
  have near : ∀ᶠ y in 𝓝 x, ∀ z ∈ sphere c ((n:ℝ)/2), ‖F x z - F y z‖ < ‖F x z‖ := by
    apply tube_eventually (isCompact_sphere _ _)
      (p := fun p => ‖F x p.2 - F p.1 p.2‖ < ‖F x p.2‖)
    intro z hz
    have ct := cont.comp (continuous_const.prodMk continuous_snd :
        Continuous (fun p : ℝ × ℂ => (x,p.2)))
    exact (isOpen_lt (ct.sub cont).norm ct.norm).mem_nhds
      (by simpa [Function.comp_def,Function.uncurry] using
        norm_pos_iff.mpr ((zeros x).free (none x hx) z hz))
  have ct : ContinuousAt (fun y => rayCount (F y) n) x := by
    apply tendsto_const_nhds.congr'
    filter_upwards [near] with y hy
    exact TauCeti.rouche (fun z _ => (zeros x).entire.analyticAt z)
      (fun z _ => (zeros y).entire.analyticAt z) hy
  exact ct.continuousWithinAt

end RealZeros
end Matheron.DoubleTilt
