import LocalBands

/-! The real shifts and tangent imaginary displacements of the
local band lemma imply the required disks of complex slopes.
The tangent direction need not have unit norm. -/
open Set MeasureTheory Metric Filter Matheron.Contact
open scoped Topology ComplexConjugate
noncomputable section
namespace Matheron.Liu

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "V" => (E →L[ℝ] ℂ)

theorem scale_mass_small {F : Set X} (k : IsCompact F) (atom : ∀ u ∈ F, μ {u} = 0) :
    ∃ a : ℝ, ∀ s ≥ a, ∀ y ∈ F, ∀ ρ m : ℝ, 0 < ρ → ρ*m = Real.exp (-s) →
      m ≤ μ.real (closedBall y ρ) → m ≤ 1 := by
  obtain ⟨δ,pδ,small⟩ := uniform_small_balls μ k atom zero_lt_one
  refine ⟨-Real.log δ,fun s hs y hy ρ m p eq upper => ?_⟩
  by_contra! h
  have bound : ρ ≤ δ := by
    refine (le_mul_of_one_le_right p.le h.le).trans (eq.le.trans ?_)
    rw [← Real.exp_log pδ,Real.exp_le_exp]
    linarith
  exact h.not_ge (upper.trans ((measureReal_mono (closedBall_subset_closedBall bound)).trans
    (small y hy).le))

private theorem shift_real {v r : V} (hv : bar v = v) (hr : bar r = r) (a : ℝ) :
    bar (v + (a:ℂ) • r) = v + (a:ℂ) • r := by
  ext1 x
  have ev : conj (v x) = v x := DFunLike.congr_fun hv x
  have er : conj (r x) = r x := DFunLike.congr_fun hr x
  change conj (v x + (a:ℂ) * r x) = v x + (a:ℂ) * r x
  rw [map_add,map_mul,Complex.conj_ofReal,ev,er]

private theorem split_slope (v l r : V) (w y z : ℂ) :
    v + w • (l + z • r) =
    w • (l + y • r) + (v + ((w*(z-y)).re:ℂ) • r) +
      (Complex.I * (w*(z-y)).im) • r := by
  have e : w*z = w*y + (((w*(z-y)).re:ℂ) + Complex.I * (w*(z-y)).im) := by
    rw [mul_comm Complex.I,Complex.re_add_im]
    ring
  simp only [smul_add,smul_smul,e]
  ext1 x
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

theorem LocalBands.of_real_tube {g : V → ℂ} {b : C(E,ℝ)} {l r : V}
    (span : ∀ i ∈ horizontal b, ∃ s t : ℂ, i = s • l + t • r)
    (dirs : ∀ t : ℝ, ∃ u ∈ (directions (summand b))ᗮ, l + (t : ℂ) • r = axis u)
    (hr : bar r = r) (P : AngularPatch μ) (k : IsCompact P.F)
    (atom : ∀ u ∈ P.F, μ {u} = 0) {K R η s₀ : ℝ}
    (hk : max 131072 (Real.exp 1) ≤ K) (hR : 2 ≤ R) (pη : 0 < η)
    (tube : ∀ y ∈ P.F, ∀ s ≥ s₀, ∀ ρ m : ℝ, 0 < ρ → ρ*m = Real.exp (-s) →
      μ.real (ball y ρ) ≤ m → m ≤ μ.real (closedBall y ρ) →
      (∀ U : ℝ, 2 ≤ U → μ.real (ball y (U*ρ)) ≤ K*U^8*m) →
      m/(K*R^8) ≤ μ.real (ball y (ρ/R)) →
      ∀ w : ℂ, w ≠ 0 → |Real.log ‖w‖ - s| ≤ 1 → ∀ v : V, bar v = v → ‖v‖ ≤ η →
        ∀ a : ℝ, |a| * m ≤ η → g (w • (l + (P.x y:ℂ) • r) + v + (Complex.I * a) • r) ≠ 0) :
    LocalBands g b := by
  obtain ⟨a,small⟩ := scale_mass_small k atom
  let ε := min 1 (η/(2*(1+‖r‖)))
  have pe : 0 < ε := by unfold ε; positivity
  have low : ε * (2*(1+‖r‖)) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have ep : ε ≤ η := by nlinarith [norm_nonneg r]
  filter_upwards [ball_mem_nhds (0:V) (half_pos pη)] with v hv real _
  refine ⟨l,r,span,dirs,X,‹MetricSpace X›,‹MeasurableSpace X›,‹BorelSpace X›,μ,
    ‹IsFiniteMeasure μ›,P,K,R,ε,max s₀ a,hk,hR,pe,min_le_left _ _,?_⟩
  rintro y hy s hs ⟨ρ,m,p,eq,lo,hi,up,down⟩ t ht z hz w hw
  have mw := mem_sphere_zero_iff_norm.mp hw
  have nz := norm_pos_iff.mp (mw.symm ▸ Real.exp_pos t : 0 < ‖w‖)
  let c := w*(z-(P.x y:ℂ))
  have cp : ‖c‖ ≤ ε := by
    unfold c
    rw [norm_mul,mw,← dist_eq_norm]
    refine (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) (Real.exp_pos _).le).trans ?_
    unfold radiusAt
    rw [mul_left_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  rw [split_slope v l r w (P.x y) z]
  apply tube y hy s ((le_max_left _ _).trans hs) ρ m p eq lo hi up down w nz
    (by rwa [mw,Real.log_exp]) _ (shift_real real hr _) _ _ _
  · have av : ‖v‖ < η/2 := by simpa using mem_ball.mp hv
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    have b := mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm c).trans cp) (norm_nonneg r)
    change ‖v‖ + |c.re| * ‖r‖ ≤ η
    linarith
  · have le := small s ((le_max_right _ _).trans hs) y hy ρ m p eq hi
    exact (mul_le_of_le_one_right (abs_nonneg _) le).trans ((Complex.abs_im_le_norm c).trans
      (cp.trans ep))

end Matheron.Liu
