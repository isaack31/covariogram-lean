import PolynomialMeans
import PowerRecurrence

/-! From square-summable power sums to the projective measures.
Continuity is required only of the largest modulus. The individual
terms may switch labels or collide. -/
open Filter Set Metric
open scoped NNReal Topology
noncomputable section
namespace Matheron.Contact

structure PowerFamily (k : ℕ) (W : ℂ → ℝ) where
  b : ℂ → ℕ → ℂ
  cont : Continuous W
  positive : ∃ z, 0 < W z
  bound : ∀ z i, ‖b z i‖ ≤ W z
  attain : ∀ z, 0 < W z → ∃ i, ‖b z i‖ = W z
  square : ∀ z, Summable (fun i => ‖b z i‖ ^ 2)
  localSum : ∀ z, ∃ B, ∀ᶠ y in 𝓝 z, (∑' i, ‖b y i‖ ^ 2) ≤ B
  polynomial : ∀ d : ℕ, 2 ≤ d → ∃ Q : Polynomial ℂ, Q.natDegree ≤ k*d ∧
    ∀ z, Q.eval z = ∑' i, b z i ^ d

variable {k : ℕ} {W : ℂ → ℝ} (A : PowerFamily k W)

theorem PowerFamily.upper (z : ℂ) (u : ℝ) (hu : W z < u) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ d : ℕ in atTop, ∀ θ,
      ‖∑' i, A.b (circleMap z (Real.exp (-(j:ℝ))) θ) i ^ d‖ ≤ u ^ d := by
  obtain ⟨v,hv,vu⟩ := exists_between hu
  have nv := ((norm_nonneg _).trans (A.bound z 0)).trans hv.le
  obtain ⟨B,hB⟩ := A.localSum z
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (hB.and (A.cont.continuousAt.eventually (gt_mem_nhds hv)))
  have lim : Tendsto (fun j : ℕ => Real.exp (-(j:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  filter_upwards [lim.eventually (gt_mem_nhds hr)] with j hj
  filter_upwards [power_absorb B nv vu,eventually_ge_atTop 2] with d hd two
  intro θ
  let y := circleMap z (Real.exp (-(j:ℝ))) θ
  have mem : y ∈ ball z r := by
    have eq : dist y z = Real.exp (-(j:ℝ)) := circleMap_mem_sphere z (Real.exp_pos _).le θ
    exact mem_ball.mpr (eq.trans_lt hj)
  obtain ⟨total,near⟩ := sub mem
  exact (power_sum_bound nv (fun i => (A.bound y i).trans (le_of_lt near))
    (A.square y) total two).trans hd

theorem PowerFamily.means (A : PowerFamily k W) : Nonempty (MeanTests k W) := by
  obtain ⟨z₀,p₀⟩ := A.positive
  obtain ⟨D,count,dense⟩ := TopologicalSpace.exists_countable_dense ℂ
  let S := insert z₀ D
  let I := {z ∈ S | 0 < W z}
  have : Countable I := ((count.insert z₀).mono (show I ⊆ S from fun _ h => h.1)).to_subtype
  obtain ⟨d,hd,lower⟩ := detect_maxima (fun x : I => A.b x) (fun x => W x)
    (fun x => x.property.2) (fun x => A.bound x) (fun x => A.attain x x.property.2)
    (fun x => A.square x)
  have anchor : z₀ ∈ I := ⟨mem_insert _ _,p₀⟩
  have start := (lower ⟨z₀,anchor⟩ _ (half_pos p₀) (half_lt_self p₀)).and
    (hd.tendsto_atTop.eventually (eventually_ge_atTop 2))
  obtain ⟨N,hN⟩ := eventually_atTop.1 start
  let e (n : ℕ) := d (n+N)
  have large (n : ℕ) : 2 ≤ e n := (hN (n+N) (Nat.le_add_left _ _)).2
  have data (n : ℕ) : ∃ p : DiskData, p.2.mass = (k:ℝ≥0) ∧ ∀ z j,
      ‖∑' i, A.b z i ^ e n‖ ≤ diskMean z j p ^ e n ∧
      ∀ u : ℝ, 0 < u → (∀ θ, ‖∑' i, A.b (circleMap z (Real.exp (-(j:ℝ))) θ) i ^ e n‖ ≤
        u ^ e n) → diskMean z j p ≤ u := by
    obtain ⟨Q,bd,eq⟩ := A.polynomial (e n) (large n)
    have nz : Q ≠ 0 := by
      have l : 0 < ‖Q.eval z₀‖ := by
        rw [eq]
        exact (pow_pos (half_pos p₀) (e n)).trans_le (hN (n+N) (Nat.le_add_left _ _)).1
      intro q
      simp [q] at l
    simpa only [eq] using polynomial_means (show 0 < e n by have := large n; omega) nz bd
  choose p mass mean using data
  refine ⟨⟨p,mass,S,dense.mono (subset_insert _ _),⟨z₀,anchor.1,p₀⟩,A.cont,?_,?_⟩⟩
  · intro z hz j u hu
    by_cases h : 0 < u
    · have l := lower ⟨z,hz,h.trans hu⟩ u h hu
      filter_upwards [(tendsto_add_atTop_nat N).eventually l] with n hn
      have q : u ^ e n ≤ ‖∑' i, A.b z i ^ e n‖ := hn
      exact le_of_pow_le_pow_left₀ (show e n ≠ 0 by have := large n; omega)
        (Real.exp_pos _).le (q.trans (mean n z j).1)
    · exact Eventually.of_forall fun _ => (le_of_not_gt h).trans (Real.exp_pos _).le
  · intro z u hu
    filter_upwards [A.upper z u hu] with j hj
    have tend : Tendsto e atTop atTop := hd.tendsto_atTop.comp (tendsto_add_atTop_nat N)
    filter_upwards [tend.eventually hj] with n hn
    exact (mean n z j).2 u (((norm_nonneg _).trans (A.bound z 0)).trans_lt hu) hn

/-- For a fixed rank the exceptional set is finite, including
possible slopes at which the whole reciprocal product vanishes. -/
theorem PowerFamily.finite_zero (A : PowerFamily k W) :
    {z : ℂ | W z = 0}.Finite := by
  obtain ⟨z₀,h₀⟩ := A.positive
  obtain ⟨d,hd,lower⟩ := detect_maxima (fun _ : Unit => A.b z₀) (fun _ => W z₀)
    (fun _ => h₀) (fun _ => A.bound z₀) (fun _ => A.attain z₀ h₀) (fun _ => A.square z₀)
  obtain ⟨n,lo,two⟩ := ((lower () (W z₀ / 2) (half_pos h₀) (half_lt_self h₀)).and
    (hd.tendsto_atTop.eventually (eventually_ge_atTop 2))).exists
  obtain ⟨Q,_,eq⟩ := A.polynomial (d n) two
  have nz : Q ≠ 0 := by
    have pos : 0 < ‖Q.eval z₀‖ := by
      rw [eq]
      exact (pow_pos (half_pos h₀) (d n)).trans_le lo
    intro h
    simp [h] at pos
  apply (Polynomial.finite_setOfPred_isRoot nz).subset
  intro z hz
  change W z = 0 at hz
  have zero (i : ℕ) : A.b z i = 0 :=
    norm_eq_zero.mp (le_antisymm ((A.bound z i).trans_eq hz) (norm_nonneg _))
  change Q.eval z = 0
  rw [eq]
  simp only [zero,zero_pow (show d n ≠ 0 by omega),tsum_zero]

/-- R z i is the reciprocal modulus of zero number i+1, with ties
repeated, or zero when it is absent. The closed disk convention is
essential at equality. -/
def ReciprocalProducts (N : ℂ → ℝ → ℝ) : Prop :=
  ∃ R : ℂ → ℕ → ℝ, (∀ z i, 0 ≤ R z i) ∧ (∀ z (i : ℕ) s, 1 ≤ Real.exp s * R z i ↔ (i:ℝ)+1 ≤ N z s) ∧
    ∀ k : ℕ, Nonempty (PowerFamily k (fun z => ∏ i ∈ Finset.range k, R z i))

/-- Only finitely many slopes fail to attain any given count. -/
theorem ReciprocalProducts.finite_small {N : ℂ → ℝ → ℝ} (h : ReciprocalProducts N) (i : ℕ) :
    {z | ∀ s, N z s < (i:ℝ)+1}.Finite := by
  obtain ⟨R,nonneg,rank,fams⟩ := h
  apply (fams (i+1)).some.finite_zero.subset
  intro z hz
  change ∏ j ∈ Finset.range (i+1), R z j = 0
  rw [Finset.prod_range_succ]
  suffices R z i = 0 by rw [this,mul_zero]
  by_contra nz
  have pos := lt_of_le_of_ne (nonneg z i) (Ne.symm nz)
  exact (hz (Real.log (R z i)⁻¹)).not_ge ((rank z i _).mp
    (by rw [Real.exp_log (inv_pos.mpr pos),inv_mul_cancel₀ nz]))

theorem ReciprocalProducts.tests {N : ℂ → ℝ → ℝ} (h : ReciprocalProducts N) :
    ProjectiveTests N := by
  obtain ⟨R,_,rank,h⟩ := h
  refine ⟨fun k z => ∏ i ∈ Finset.range k, R z i,fun k => (h k).some.means,?_⟩
  intro z pos k s
  dsimp only at pos ⊢
  rw [Finset.prod_range_succ,← rank]
  have hpos := pos k
  conv_rhs => rw [← mul_le_mul_iff_right₀ hpos,mul_one,mul_left_comm]

end Matheron.Contact
