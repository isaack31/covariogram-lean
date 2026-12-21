import TurnFactors

/-! A quantitative turn for a normalized product. Uniform approximation
by the crossing quadratic gives both boundary inequalities and the total
count. If there is no real collision, one factor misses the entire box. -/
open Set Metric Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace Matheron.DoubleTilt.Turn

variable {F G : ℂ → ℂ → ℂ} {r : ℝ}

private theorem square_count {R : ℝ} (pos : 0 < R) :
    count ((id : ℂ → ℂ)^2) R = 2 := by
  have eq : count ((id : ℂ → ℂ)^2) R =
      ∑ z ∈ ({0} : Finset ℂ), analyticOrderNatAt ((id : ℂ → ℂ)^2) z := by
    refine finsum_mem_eq_sum_of_subset _ ?_ (by simpa using mem_ball_self (x := (0:ℂ)) pos)
    rintro z ⟨_,live⟩
    by_contra no
    have ne : z ≠ 0 := by simpa using no
    have nz : ((id : ℂ → ℂ)^2) z ≠ 0 := pow_ne_zero _ ne
    exact live (by simp [analyticOrderNatAt,analyticOrderAt_eq_zero.mpr (Or.inr nz)])
  rw [eq,Finset.sum_singleton,analyticOrderNatAt,analyticOrderAt_pow analyticAt_id,
    analyticOrderAt_id]
  norm_num

def NearCrossing (P : ℂ → ℂ → ℂ) (r : ℝ) : Prop :=
  ∀ v ∈ closedBall (0:ℂ) r, ∀ u ∈ closedBall (0:ℂ) (3*r),
    ‖P v u - (u^2-v^2)‖ < r^2/4

variable {P : ℂ → ℂ → ℂ}

private theorem NearCrossing.bound (near : NearCrossing P r) (hr : 0 < r)
    (v : ℂ) (hv : v ∈ closedBall 0 r) (u : ℂ) (hu : u ∈ sphere (0:ℂ) (3*r)) :
    ‖u^2-P v u‖ < ‖u^2‖ := by
  have h := near v hv u (sphere_subset_closedBall hu)
  have tri := norm_sub_le (v^2) (P v u - (u^2-v^2))
  rw [show v^2 - (P v u - (u^2-v^2)) = u^2-P v u by ring,norm_pow] at tri
  have size := mem_closedBall_zero_iff.mp hv
  rw [norm_pow,mem_sphere_zero_iff_norm.mp hu]
  nlinarith [sq_pos_of_pos hr,sq_le_sq₀ (norm_nonneg v) hr.le |>.mpr size]

theorem NearCrossing.two (near : NearCrossing P r) (hr : 0 < r)
    (v : ℂ) (hv : v ∈ closedBall 0 r) (an : Differentiable ℂ (P v)) :
    count (P v) (3*r) = 2 := by
  refine Eq.trans ?_ (square_count (show 0 < 3*r by positivity))
  symm
  exact TauCeti.rouche (f := ((id : ℂ → ℂ)^2)) (g := P v)
    (fun _ _ => analyticAt_id.pow 2) (fun u _ => an.analyticAt u) (near.bound hr v hv)

private theorem NearCrossing.small (near : NearCrossing P r) (hr : 0 < r)
    (v : ℂ) (hv : v ∈ sphere (0:ℂ) r) (w : ℂ) (hw : w ∈ ({v,-v} : Set ℂ))
    (u : ℂ) (hu : u ∈ sphere w (r/2)) : 2 * ‖P v w‖ < ‖P v u‖ := by
  have size : ‖w‖ = r ∧ w^2 = v^2 := by
    rcases mem_insert_iff.mp hw with rfl|e
    · exact ⟨mem_sphere_zero_iff_norm.mp hv,rfl⟩
    rw [mem_singleton_iff.mp e,norm_neg,neg_sq]
    exact ⟨mem_sphere_zero_iff_norm.mp hv,rfl⟩
  have dist : ‖u-w‖ = r/2 := by rwa [← dist_eq_norm,← mem_sphere]
  have low := norm_sub_norm_le (w+w) (w-u)
  rw [show w+w-(w-u) = u+w by abel,norm_sub_rev w u,dist,← two_smul ℝ,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),size.1] at low
  have hi := norm_add_le (u-w) w
  rw [sub_add_cancel,dist,size.1] at hi
  have a := near v (sphere_subset_closedBall hv) w (by
    rw [mem_closedBall_zero_iff,size.1]; linarith)
  rw [size.2,sub_self,sub_zero] at a
  have b := near v (sphere_subset_closedBall hv) u (by
    rw [mem_closedBall_zero_iff]; linarith)
  rw [norm_sub_rev,← size.2,sq_sub_sq, mul_comm (u+w) (u-w)] at b
  have prod := (norm_sub_norm_le _ _).trans_lt b
  rw [norm_mul,dist] at prod
  nlinarith [mul_le_mul_of_nonneg_left low hr.le]

def Misses (F : ℂ → ℂ → ℂ) (r : ℝ) : Prop :=
  ∀ v ∈ closedBall (0:ℂ) r, ∀ u ∈ closedBall (0:ℂ) (3*r), F v u ≠ 0

private theorem misses_of_zero (hr : 0 < r) (ct : Continuous (Function.uncurry F))
    (df : ∀ v, Differentiable ℂ (F v))
    (free : ∀ v ∈ closedBall (0:ℂ) r, ∀ u ∈ sphere (0:ℂ) (3*r), F v u ≠ 0)
    (zero : count (F r) (3*r) = 0) : Misses F r :=
  fun v hv => no_root (df v) (by positivity) (free v hv)
    ((count_eq hr ct df free v hv).trans zero)

/-- With no common real zero, every zero of the product throughout
the closed box belongs to one and the same factor. -/
theorem one_factor (hr : 0 < r)
    (cf : Continuous (Function.uncurry F)) (cg : Continuous (Function.uncurry G))
    (df : ∀ v, Differentiable ℂ (F v)) (dg : ∀ v, Differentiable ℂ (G v))
    (near : NearCrossing (F*G) r)
    (real : ∀ t ∈ Icc (-r) r, ∀ u ∈ closedBall (0:ℂ) (3*r),
      F t u * G t u = 0 → F t (conj u) * G t (conj u) = 0)
    (disjoint : ∀ t ∈ Icc (-r) r, ∀ y ∈ Icc (-(3*r)) (3*r), F t y = 0 → G t y ≠ 0) :
    Misses F r ∨ Misses G r := by
  have free (v : ℂ) (hv : v ∈ closedBall 0 r) (u : ℂ) (hu : u ∈ sphere (0:ℂ) (3*r)) :
      F v u * G v u ≠ 0 := by
    intro hit
    have low := near.bound hr v hv u hu
    change (F * G) v u = 0 at hit
    rw [hit,sub_zero] at low
    exact low.false
  have first : (r:ℂ) ∈ closedBall (0:ℂ) r := by simp [mem_closedBall,abs_of_pos hr]
  have two := near.two hr r first ((df r).mul (dg r))
  change count (F r * G r) (3*r) = 2 at two
  rw [count_mul (df r) (dg r) (by positivity) (free r first)] at two
  by_cases a : count (F r) (3*r) = 0
  · exact .inl (misses_of_zero hr cf df
      (fun v hv u hu e => free v hv u hu (mul_eq_zero_of_left e _)) a)
  by_cases b : count (G r) (3*r) = 0
  · exact .inr (misses_of_zero hr cg dg
      (fun v hv u hu e => free v hv u hu (mul_eq_zero_of_right _ e)) b)
  obtain ⟨t,ht,y,hy,lf,rg⟩ :=
    common_zero hr cf cg df dg free (by omega) (by omega) (near.small hr) real
  exact (disjoint t ht y hy lf rg).elim

/-- First fix a small radius, then pass far enough along the sequence.
The limiting unit has been normalized at the origin. -/
theorem turns_of_limit {A B : ℕ → ℂ → ℂ → ℂ} {U : ℂ × ℂ → ℂ}
    (ca : ∀ n, Continuous (Function.uncurry (A n))) (cb : ∀ n, Continuous (Function.uncurry (B n)))
    (da : ∀ n v, Differentiable ℂ (A n v)) (db : ∀ n v, Differentiable ℂ (B n v))
    (cu : ContinuousAt U 0) (unit : U 0 = 1)
    (lim : TendstoLocallyUniformly (fun n => Function.uncurry (A n * B n))
      (fun p => U p * (p.2^2-p.1^2)) atTop) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop,
      (∀ t ∈ Icc (-r) r, ∀ u ∈ closedBall (0:ℂ) (3*r),
        A n t u * B n t u = 0 → A n t (conj u) * B n t (conj u) = 0) →
      (∀ t ∈ Icc (-r) r, ∀ y ∈ Icc (-(3*r)) (3*r), A n t y = 0 → B n t y ≠ 0) →
      Misses (A n) r ∨ Misses (B n) r := by
  obtain ⟨δ,pδ,near⟩ := Metric.continuousAt_iff.mp cu (1/80) (by norm_num)
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [pos,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (show (0:ℝ) < δ/3 by positivity))] with r hr hδ
  change r < δ/3 at hδ
  have conv := tendstoLocallyUniformly_iff_forall_isCompact.mp lim _
    ((isCompact_closedBall (0:ℂ) r).prod (isCompact_closedBall (0:ℂ) (3*r)))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp conv (r^2/8) (by positivity)] with n hn
  apply one_factor hr (ca n) (cb n) (da n) (db n)
  intro v hv u hu
  have approx := hn (v,u) ⟨hv,hu⟩
  let z := u^2-v^2
  change dist (U (v,u) * z) ((A n * B n) v u) < r^2/8 at approx
  rw [dist_comm,dist_eq_norm] at approx
  have a := mem_closedBall_zero_iff.mp hv
  have b := mem_closedBall_zero_iff.mp hu
  have small := near (x := (v,u)) (by
    rw [dist_zero_right,Prod.norm_def]
    exact max_lt (a.trans_lt (by linarith)) (b.trans_lt (by linarith)))
  rw [unit,dist_eq_norm] at small
  have size : ‖z‖ ≤ 10*r^2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,norm_pow]
    nlinarith [(sq_le_sq₀ (norm_nonneg v) hr.le).mpr a,
      (sq_le_sq₀ (norm_nonneg u) (by positivity)).mpr b]
  have error : ‖U (v,u)*z-z‖ ≤ r^2/8 := by
    rw [← sub_one_mul,norm_mul]
    exact (mul_le_mul small.le size (norm_nonneg _) (by norm_num)).trans (by linarith)
  have tri := dist_triangle ((A n * B n) v u) (U (v,u)*z) z
  simp only [dist_eq_norm] at tri
  exact tri.trans_lt
    ((add_lt_add_of_lt_of_le approx error).trans_eq (by ring))

end Matheron.DoubleTilt.Turn
