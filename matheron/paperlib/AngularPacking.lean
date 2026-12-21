import AngularRadius

/-! A local estimate for directions at which a radius test fails. -/
open MeasureTheory Set Metric
open scoped ENNReal
namespace Matheron.Contact
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- At each step take a centre within a factor two of the least remaining
radius. Remove its measurable set from the budget. The set of centres may
be nonmeasurable, and no maximal family needs to be selected. -/
theorem packing_cost (A B : Set X) (r : X → ℝ) (P : X → Set X) {a b C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ C)
    (rad : ∀ x ∈ A, a ≤ r x) (mass : ∀ x ∈ A, b ≤ μ.real (P x))
    (meas : ∀ x ∈ A, MeasurableSet (P x)) (sub : ∀ x ∈ A, P x ⊆ B)
    (localCost : ∀ z ∈ A, μ.real {x ∈ A | r z ≤ 2*r x ∧ ¬ Disjoint (P x) (P z)}
      ≤ C * μ.real (P z)) :
    μ.real A ≤ C * μ.real B := by
  suffices step : ∀ n : ℕ, ∀ D E : Set X, D ⊆ A → (∀ x ∈ D, P x ⊆ E) →
      μ.real E < n * b → μ.real D ≤ C * μ.real E by
    obtain ⟨n,hn⟩ := exists_nat_gt (μ.real B / b)
    exact step n A B Subset.rfl sub ((div_lt_iff₀ hb).mp hn)
  intro n
  induction n with
  | zero =>
    intro D E _ _ budget
    rw [Nat.cast_zero,zero_mul] at budget
    exact (budget.not_ge measureReal_nonneg).elim
  | succ n ih =>
    intro D E incl cover budget
    rcases D.eq_empty_or_nonempty with h | ne
    · rw [h,measureReal_empty]
      exact mul_nonneg hc measureReal_nonneg
    have low : ∀ t ∈ r '' D, a ≤ t := by
      rintro _ ⟨x,hx,rfl⟩
      exact rad x (incl hx)
    have pos := ha.trans_le (le_csInf (ne.image r) low)
    obtain ⟨_,⟨z,hz,rfl⟩,lt⟩ := exists_lt_of_csInf_lt (ne.image r)
      (show sInf (r '' D) < 2 * sInf (r '' D) by linarith)
    have az := incl hz
    let U := {x ∈ A | r z ≤ 2*r x ∧ ¬ Disjoint (P x) (P z)}
    have cost : μ.real U ≤ C * μ.real (P z) := localCost z az
    have left : ∀ x ∈ D \ U, P x ⊆ E \ P z := by
      rintro x ⟨dx,out⟩ y hy
      refine ⟨cover x dx hy,fun h => out ⟨incl dx,?_,not_disjoint_iff.mpr ⟨y,hy,h⟩⟩⟩
      exact lt.le.trans (mul_le_mul_of_nonneg_left
        (csInf_le ⟨a,low⟩ (mem_image_of_mem r dx)) (by norm_num))
    have rem := measureReal_sdiff (μ := μ) (cover z hz) (meas z az)
    have smaller : μ.real (E \ P z) < n*b := by
      rw [rem]
      rw [Nat.cast_succ,add_mul,one_mul] at budget
      linarith only [budget,mass z az]
    have rest := ih (D \ U) (E \ P z) (fun _ hx => incl hx.1) left smaller
    rw [rem,mul_sub] at rest
    have split : D ⊆ (D \ U) ∪ U := fun x hx => by
      by_cases h : x ∈ U
      · exact Or.inr h
      · exact Or.inl ⟨hx,h⟩
    exact (measureReal_mono split).trans ((measureReal_union_le _ _).trans (by
      linarith only [cost,rest]))

variable [PseudoMetricSpace X]

/-- Sum over dyadic classes of the moving radius. Neither the radius field
nor the exceptional set has to be measurable. -/
theorem cluster_cost (A : Set X) (x r : X → ℝ) (w : ℝ)
    {a R Q H : ℝ} (ha : 0 < a) (hr : 0 < R) (hq : 0 < Q) (hh : 0 < H)
    (chart : ∀ u ∈ A, ∀ v ∈ A, dist u v ≤ |x u - x v|)
    (start : ∀ u ∈ A, a ≤ r u)
    (near : ∀ u ∈ A, |x u - w| ≤ R * r u)
    (small : ∀ u ∈ A, μ.real (ball u (r u / Q)) ≤ H / r u) :
    μ.real A ≤ (4*R*Q+1) * (H/a) * 2 := by
  let t (n : ℕ) := 2^n * a
  let E (n : ℕ) := {u ∈ A | t n ≤ r u ∧ r u < 2*t n}
  have sub : A ⊆ ⋃ n, E n := by
    intro u hu
    obtain ⟨n,l,h⟩ := exists_nat_pow_near ((one_le_div ha).mpr (start u hu))
      (by norm_num : (1:ℝ) < 2)
    rw [pow_succ'] at h
    refine mem_iUnion.mpr ⟨n,hu,(le_div_iff₀ ha).mp l,?_⟩
    rw [div_lt_iff₀ ha,mul_assoc] at h
    exact h
  let C := (4*R*Q+1) * (H/a)
  have hc : 0 < C := by unfold C; positivity
  have cost (n : ℕ) : μ (E n) ≤ ENNReal.ofReal (C * ((1/2:ℝ)^n)) := by
    have pt : 0 < t n := by unfold t; positivity
    have cmp := chart_mass μ (E n) x w (R := R*(2*t n)) (r := t n / Q)
      (div_pos pt hq) (b := ENNReal.ofReal (H/t n))
      (fun u hu v hv => chart u hu.1 v hv.1)
      (fun u hu => (near u hu.1).trans (mul_le_mul_of_nonneg_left hu.2.2.le hr.le))
      (fun u hu => by
        have m := (measureReal_mono (μ := μ) (ball_subset_ball (x := u)
          (div_le_div_of_nonneg_right hu.2.1 hq.le))).trans ((small u hu.1).trans
            (div_le_div_of_nonneg_left hh.le pt hu.2.1))
        have l := ENNReal.ofReal_le_ofReal m
        rw [ofReal_measureReal] at l
        exact l)
    rw [← ENNReal.ofReal_mul (by positivity)] at cmp
    refine cmp.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [show 2*(R*(2*t n))/(t n/Q) = 4*R*Q by field_simp; ring]
    unfold C t
    rw [div_pow,one_pow]
    field_simp
  have g := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left C
  have le := (measure_mono sub).trans ((measure_iUnion_le E).trans (tsum_le_tsum cost))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) g.summable,g.tsum_eq,
    show (1 - 1/2 : ℝ)⁻¹ = 2 by norm_num] at le
  simpa only [measureReal_def, ENNReal.toReal_ofReal (show 0 ≤ C*2 by positivity)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top le

/-- Charge the centres to disjoint subsets of B. The two applications use
(R,Q) equal to (U,1) and (1,U), respectively. -/
theorem moving_cost (A B : Set X) (x r : X → ℝ) (P : X → Set X)
    {a b R Q H L : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < R) (hq : 0 < Q)
    (hh : 0 < H) (hl : 0 < L)
    (chart : ∀ u ∈ A, ∀ v ∈ A, dist u v ≤ |x u - x v| ∧ |x u - x v| ≤ 2*dist u v)
    (bounds : ∀ u ∈ A, a ≤ r u ∧ r u ≤ b)
    (meas : ∀ u ∈ A, MeasurableSet (P u)) (sub : ∀ u ∈ A, P u ⊆ B)
    (size : ∀ u ∈ A, P u ⊆ closedBall u (R * r u))
    (big : ∀ u ∈ A, L / r u ≤ μ.real (P u))
    (small : ∀ u ∈ A, μ.real (ball u (r u / Q)) ≤ H / r u) :
    μ.real A ≤ ((24*R*Q+1)*4*H/L) * μ.real B := by
  have pos (u) (hu : u ∈ A) := ha.trans_le (bounds u hu).1
  refine packing_cost μ A B r P ha (div_pos hl hb) (by positivity)
    (fun u hu => (bounds u hu).1)
    (fun u hu => (div_le_div_of_nonneg_left hl.le (pos u hu) (bounds u hu).2).trans
      (big u hu)) meas sub ?_
  intro z hz
  let D := {u ∈ A | r z ≤ 2*r u ∧ ¬ Disjoint (P u) (P z)}
  have close (u) (hu : u ∈ D) : |x u - x z| ≤ (6*R) * r u := by
    obtain ⟨y,hy,hz'⟩ := not_disjoint_iff.mp hu.2.2
    have d1 := mem_closedBall.mp (size u hu.1 hy)
    have d2 := mem_closedBall.mp (size z hz hz')
    rw [dist_comm y u] at d1
    refine (chart u hu.1 z hz).2.trans ?_
    linarith only [dist_triangle u y z,d1,d2,mul_le_mul_of_nonneg_left hu.2.1 hr.le]
  have p := pos z hz
  refine (cluster_cost μ D x r (x z) (half_pos p) (mul_pos (by norm_num : (0:ℝ)<6) hr)
    hq hh (fun u hu v hv => (chart u hu.1 v hv.1).1)
    (fun u hu => by linarith only [hu.2.1]) close (fun u hu => small u hu.1)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (big z hz)
    (show 0 ≤ (24*R*Q+1)*4*H/L by positivity))
  field_simp
  ring

variable [OpensMeasurableSpace X]

def BadRadius (μ : Measure X) (r : X → ℝ) (h K U : ℝ) (u : X) : Prop :=
  K * U^8 * (h / r u) < μ.real (ball u (U*r u)) ∨
    μ.real (ball u (r u/U)) < (h / r u) / (K*U^8)

/-- The bad centres at one multiplier have a summable local cost. -/
theorem bad_scale {A : Set X} (x r : X → ℝ) (o : X) {ρ a h K U : ℝ}
    (pr : 0 < ρ) (ha : 0 < a) (hh : 0 < h) (hk : 0 < K) (hu : 2 ≤ U)
    (chart : ∀ u ∈ A, ∀ v ∈ A, dist u v ≤ |x u - x v| ∧ |x u - x v| ≤ 2*dist u v)
    (inside : A ⊆ closedBall o ρ)
    (grow : ∀ t : ℝ, 1 ≤ t → μ.real (closedBall o (t*ρ)) ≤ t^2 * μ.real (closedBall o ρ))
    (bounds : ∀ u ∈ A, a ≤ r u ∧ r u ≤ 2*ρ)
    (bal : ∀ u ∈ A, μ.real (ball u (r u)) ≤ h/r u ∧ h/r u ≤ μ.real (closedBall u (r u))) :
    μ.real {u ∈ A | BadRadius μ r h K U u} ≤
      (1800 / (K*U^5)) * μ.real (closedBall o ρ) := by
  have one : 1 ≤ U := by linarith
  have pu : 0 < U := by linarith
  let D := {u ∈ A | K * U^8 * (h/r u) < μ.real (ball u (U*r u))}
  let E := {u ∈ A | μ.real (ball u (r u/U)) < (h/r u)/(K*U^8)}
  let B := closedBall o ((3*U)*ρ)
  have incl (u) (hu : u ∈ A) : closedBall u (U*r u) ⊆ B := by
    intro z hz
    exact mem_closedBall.mpr ((dist_triangle z u o).trans (by
      linarith only [mem_closedBall.mp hz,mem_closedBall.mp (inside hu),
        mul_le_mul_of_nonneg_left (bounds u hu).2 pu.le,
        mul_le_mul_of_nonneg_right one pr.le]))
  have high : μ.real D ≤ ((24*U+1)*4/(K*U^8)) * μ.real B := by
    have le := moving_cost μ D B x r (fun u => ball u (U*r u))
      ha (show 0 < 2*ρ by positivity) pu zero_lt_one hh
      (show 0 < K*U^8*h by positivity) (fun u i v j => chart u i.1 v j.1)
      (fun u i => bounds u i.1) (fun _ _ => measurableSet_ball)
      (fun u i => ball_subset_closedBall.trans (incl u i.1))
      (fun _ _ => ball_subset_closedBall)
      (fun u i => by rw [mul_div_assoc]; exact i.2.le)
      (fun u i => by rw [div_one]; exact (bal u i.1).1)
    rw [show (24*U*1+1)*4*h/(K*U^8*h) = (24*U+1)*4/(K*U^8) by
      rw [mul_one,mul_div_mul_right _ _ hh.ne']] at le
    exact le
  have low : μ.real E ≤ ((24*U+1)*4/(K*U^8)) * μ.real B := by
    have le := moving_cost μ E B x r (fun u => closedBall u (r u))
      ha (show 0 < 2*ρ by positivity) zero_lt_one pu
      (show 0 < h/(K*U^8) by positivity) hh (fun u i v j => chart u i.1 v j.1)
      (fun u i => bounds u i.1) (fun _ _ => isClosed_closedBall.measurableSet)
      (fun u i => (closedBall_subset_closedBall (le_mul_of_one_le_left
        (ha.trans_le (bounds u i.1).1).le one)).trans (incl u i.1))
      (fun u _ => by rw [one_mul])
      (fun u i => (bal u i.1).2)
      (fun u i => by rw [div_right_comm]; exact i.2.le)
    rw [show (24*1*U+1)*4*(h/(K*U^8))/h = (24*U+1)*4/(K*U^8) by
      rw [mul_one]; field_simp] at le
    exact le
  have sub : {u ∈ A | BadRadius μ r h K U u} ⊆ D ∪ E := by
    rintro u ⟨hu,l|l⟩
    · exact Or.inl ⟨hu,l⟩
    · exact Or.inr ⟨hu,l⟩
  refine (measureReal_mono sub).trans ((measureReal_union_le D E).trans ((add_le_add high low).trans ?_))
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_left (grow (3*U) (by linarith)) (by positivity)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  field_simp
  linarith

omit [OpensMeasurableSpace X] in
/-- Dyadic tests suffice with one fixed loss in the constant. -/
theorem all_multipliers {r : X → ℝ} {h K : ℝ} (hk : 0 < K) {y : X} (hh : 0 < h) (py : 0 < r y)
    (test : ∀ n : ℕ, ¬ BadRadius μ r h K (2 * 2^n) y)
    (U : ℝ) (hu : 2 ≤ U) :
    μ.real (ball y (U*r y)) ≤ (K*256) * U^8 * (h / r y) ∧
    (h / r y) / ((K*256)*U^8) ≤ μ.real (ball y (r y/U)) := by
  obtain ⟨n,l,g⟩ := exists_nat_pow_near (show 1 ≤ U by linarith) (by norm_num : (1:ℝ) < 2)
  rw [pow_succ'] at g
  have cmp : K * (2 * (2:ℝ)^n)^8 ≤ (K*256) * U^8 := by
    rw [mul_pow,← mul_assoc]
    rw [show (2:ℝ)^8 = 256 by norm_num]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l 8) (show 0 ≤ K*256 by positivity)
  have up : μ.real (ball y (2*2^n*r y)) ≤ K * (2*2^n)^8 * (h/r y) :=
    le_of_not_gt fun bad => test n (.inl bad)
  have lo : (h/r y) / (K*(2*2^n)^8) ≤ μ.real (ball y (r y/(2*2^n))) :=
    le_of_not_gt fun bad => test n (.inr bad)
  constructor
  · exact (measureReal_mono (ball_subset_ball (mul_le_mul_of_nonneg_right g.le py.le))).trans
      (up.trans (mul_le_mul_of_nonneg_right cmp (div_pos hh py).le))
  · exact (div_le_div_of_nonneg_left (div_pos hh py).le (by positivity) cmp).trans
      (lo.trans (measureReal_mono (ball_subset_ball (div_le_div_of_nonneg_left py.le
        (by linarith) g.le))))

/-- Local exceptional mass for an arbitrary dyadic constant. Taking the
outer ball to contain the whole space gives a bound on any single chart. -/
theorem bad_mass {A : Set X} (x r : X → ℝ) (o : X) {ρ a h : ℝ}
    (pr : 0 < ρ) (ha : 0 < a) (hh : 0 < h)
    (chart : ∀ u ∈ A, ∀ v ∈ A, dist u v ≤ |x u - x v| ∧ |x u - x v| ≤ 2*dist u v)
    (inside : A ⊆ closedBall o ρ)
    (mass : 0 < μ.real (closedBall o ρ)) {K : ℝ} (hk : 0 < K)
    (grow : ∀ t : ℝ, 1 ≤ t → μ.real (closedBall o (t*ρ)) ≤ t^2 * μ.real (closedBall o ρ))
    (bounds : ∀ u ∈ A, a ≤ r u ∧ r u ≤ 2*ρ)
    (bal : ∀ u ∈ A, μ.real (ball u (r u)) ≤ h/r u ∧ h/r u ≤ μ.real (closedBall u (r u))) :
    μ.real {y ∈ A | ∃ U : ℝ, 2 ≤ U ∧ BadRadius μ r h (K*256) U y} ≤
      1800 / (31*K) * μ.real (closedBall o ρ) := by
  let E (n : ℕ) := {u ∈ A | BadRadius μ r h K (2 * 2^n) u}
  let M := μ.real (closedBall o ρ)
  have pm : 0 < M := mass
  let C := (1800 / (K*32)) * M
  have pc : 0 < C := by unfold C; positivity
  have cost (n : ℕ) : μ (E n) ≤ ENNReal.ofReal (C * ((1/32:ℝ)^n)) := by
    have hu : (2:ℝ) ≤ 2 * 2^n := le_mul_of_one_le_right (by norm_num)
      (one_le_pow₀ (by norm_num))
    have step := bad_scale μ x r o pr ha hh hk
      hu chart inside grow bounds bal
    have eq : (1800 / (K*(2 * (2:ℝ)^n)^5)) * M = C * ((1/32:ℝ)^n) := by
      unfold C
      rw [mul_pow,← pow_mul, mul_comm n 5,pow_mul,div_pow,one_pow]
      norm_num
      field_simp
    have le := ENNReal.ofReal_le_ofReal (step.trans_eq eq)
    rw [ofReal_measureReal] at le
    exact le
  have g := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/32)
    (by norm_num)).mul_left C
  have sub : {y ∈ A | ∃ U : ℝ, 2 ≤ U ∧ BadRadius μ r h (K*256) U y} ⊆ ⋃ n, E n := by
    rintro y ⟨hy,U,hu,bad⟩
    by_contra out
    have test := all_multipliers μ (r := r) hk hh (ha.trans_le (bounds y hy).1)
      (fun n fail => out (mem_iUnion.mpr ⟨n,hy,fail⟩)) U hu
    exact bad.elim test.1.not_gt test.2.not_gt
  have le := (measure_mono sub).trans ((measure_iUnion_le E).trans (tsum_le_tsum cost))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) g.summable,g.tsum_eq,
    show C * (1 - 1/32)⁻¹ = 1800 / (31*K) * M by unfold C; norm_num; field_simp] at le
  have pos : 0 ≤ 1800 / (31*K) * M := by positivity
  have result := ENNReal.toReal_mono ENNReal.ofReal_ne_top le
  rw [ENNReal.toReal_ofReal pos] at result
  exact result

/-- A quarter of the mass in a single chart is sufficient. -/
theorem good_centre {A : Set X} (x r : X → ℝ) (o : X) {ρ a h : ℝ}
    (pr : 0 < ρ) (ha : 0 < a) (hh : 0 < h)
    (chart : ∀ u ∈ A, ∀ v ∈ A, dist u v ≤ |x u - x v| ∧ |x u - x v| ≤ 2*dist u v)
    (inside : A ⊆ closedBall o ρ)
    (mass : 0 < μ.real (closedBall o ρ)) (share : μ.real (closedBall o ρ)/4 ≤ μ.real A)
    (grow : ∀ t : ℝ, 1 ≤ t → μ.real (closedBall o (t*ρ)) ≤ t^2 * μ.real (closedBall o ρ))
    (bounds : ∀ u ∈ A, a ≤ r u ∧ r u ≤ 2*ρ)
    (bal : ∀ u ∈ A, μ.real (ball u (r u)) ≤ h/r u ∧ h/r u ≤ μ.real (closedBall u (r u))) :
    ∃ y ∈ A, ∀ U : ℝ, 2 ≤ U →
      μ.real (ball y (U*r y)) ≤ 131072 * U^8 * (h / r y) ∧
      (h / r y) / (131072*U^8) ≤ μ.real (ball y (r y/U)) := by
  have le := bad_mass μ x r o pr ha hh chart inside mass
    (by norm_num : (0:ℝ)<512) grow bounds bal
  have lt := lt_of_le_of_lt le (lt_of_lt_of_le (by linarith only [mass]) share)
  obtain ⟨y,hy,out⟩ := Set.not_subset.mp (fun h => lt.not_ge (measureReal_mono h))
  refine ⟨y,hy,fun U hu => ?_⟩
  have ok : ¬ BadRadius μ r h 131072 U y := fun bad =>
    out ⟨hy,U,hu,by norm_num; exact bad⟩
  exact ⟨le_of_not_gt fun h => ok (.inl h),le_of_not_gt fun h => ok (.inr h)⟩

/-- Local selection for a short cell. The ball is chosen before the chart
subset, so the same radius works for every subset with enough mass. -/
theorem short_selection (o : X) {h : ℝ} (hh : 0 < h) (mass : 0 < μ.real univ) :
    ∃ r ρ : ℝ, 0 < r ∧ r ≤ ρ ∧ μ.real (ball o r) ≤ h / r ∧ h / r ≤ μ.real (closedBall o r) ∧
      (h/r^3)*ρ^2 ≤ μ.real (closedBall o ρ) ∧
      ∀ (F : Set X) (x : X → ℝ),
        (∀ u ∈ F, ∀ v ∈ F, dist u v ≤ |x u - x v| ∧ |x u - x v| ≤ 2*dist u v) →
        μ.real (closedBall o ρ)/4 ≤ μ.real (F ∩ closedBall o ρ) →
        ∃ y ∈ F ∩ closedBall o ρ, ∃ s : ℝ, 0 < s ∧ s ≤ 2*ρ ∧
          μ.real (ball y s) ≤ h/s ∧ h/s ≤ μ.real (closedBall y s) ∧
          ∀ U : ℝ, 2 ≤ U →
            μ.real (ball y (U*s)) ≤ 131072 * U^8 * (h/s) ∧
            (h/s)/(131072*U^8) ≤ μ.real (ball y (s/U)) := by
  choose r pos lo hi using fun y => balanced_radius μ mass y hh
  have p := pos o
  have c : 0 < h/(r o)^3 := by positivity
  have init : h/(r o)^3 * (r o)^2 ≤ μ.real (closedBall o (r o)) := by
    rw [show h/(r o)^3 * (r o)^2 = h/r o by field_simp]
    exact hi o
  obtain ⟨ρ,le,hit,grow⟩ := quadratic_ball μ o p c init
  have pr := p.trans_le le
  refine ⟨r o,ρ,p,le,lo o,hi o,hit,fun F x chart share => ?_⟩
  have bounds : ∀ u ∈ F ∩ closedBall o ρ, h/μ.real univ ≤ r u ∧ r u ≤ 2*ρ := by
    rintro u ⟨_,hu⟩
    constructor
    · rw [div_le_iff₀ mass,mul_comm]
      exact (div_le_iff₀ (pos u)).mp ((hi u).trans (measureReal_mono (subset_univ _)))
    · have cmp := radius_dist μ hh (pos u) p (lo u) (hi u) (lo o) (hi o)
      rw [Real.dist_eq,abs_le] at cmp
      linarith only [cmp.2,mem_closedBall.mp hu,le]
  obtain ⟨y,hy,test⟩ := good_centre μ (A := F ∩ closedBall o ρ) x r o pr (div_pos hh mass) hh
    (fun u i v j => chart u i.1 v j.1) inter_subset_right
    ((mul_pos c (sq_pos_of_pos pr)).trans_le hit) share grow bounds (fun u _ => ⟨lo u,hi u⟩)
  exact ⟨y,hy,r y,pos y,(bounds y hy).2,lo y,hi y,test⟩

/-- The distance estimate in slope coordinates at the midpoint n + 1/2.
Only the upper bound on the logarithmic mass index is used. -/
theorem short_anchor {F : Set X} (x : X → ℝ) {o : X} (ho : o ∈ F)
    (chart : ∀ u ∈ F, ∀ v ∈ F, dist u v ≤ |x u - x v| ∧ |x u - x v| ≤ 2*dist u v)
    {n d h r : ℝ} (mid : h = Real.exp (-(n+1/2))) (pr : 0 < r)
    (lo : μ.real (ball o r) ≤ h / r) (hi : h / r ≤ μ.real (closedBall o r))
    (index : -Real.log (h/r) < d+1)
    (density : ∀ ρ : ℝ, r ≤ ρ → (h/r^3)*ρ^2 ≤ μ.real (closedBall o ρ) →
      μ.real (closedBall o ρ)/4 ≤ μ.real (F ∩ closedBall o ρ)) :
    ∃ y ∈ F, |x o - x y| ≤ 2 * Real.sqrt (μ.real univ) * Real.exp (1-n+3*d/2) ∧
      ∃ s : ℝ, 0 < s ∧ μ.real (ball y s) ≤ h/s ∧ h/s ≤ μ.real (closedBall y s) ∧
        ∀ U : ℝ, 2 ≤ U →
          μ.real (ball y (U*s)) ≤ 131072 * U^8 * (h/s) ∧
          (h/s)/(131072*U^8) ≤ μ.real (ball y (s/U)) := by
  have hh : 0 < h := mid.symm ▸ Real.exp_pos _
  have mass := (div_pos hh pr).trans_le (hi.trans (measureReal_mono (subset_univ _)))
  obtain ⟨r',ρ,p',le,l,u,g,select⟩ := short_selection μ o hh mass
  have eq : r' = r := dist_le_zero.mp (by simpa using radius_dist μ hh p' pr l u lo hi)
  subst r'
  obtain ⟨y,⟨hy,near⟩,s,ps,_,low,high,test⟩ := select F x chart (density ρ le g)
  refine ⟨y,hy,(chart o ho y hy).2.trans ?_,s,ps,low,high,test⟩
  have rad : r ≤ Real.exp (-(n+1/2) + (d+1)) := by
    rw [Real.exp_add,← mid]
    have lower : Real.exp (-(d+1)) ≤ h/r := by
      rw [← Real.log_le_log_iff (Real.exp_pos _) (div_pos hh pr),Real.log_exp]
      linarith
    rw [Real.exp_neg,le_div_iff₀ pr,inv_mul_eq_div] at lower
    exact (div_le_iff₀ (Real.exp_pos _)).mp lower
  have ratio : r^3/h ≤ (Real.exp (1-n+3*d/2))^2 := by
    apply (div_le_iff₀ hh).mpr
    refine (pow_le_pow_left₀ pr.le rad 3).trans ?_
    rw [mid,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith
  have bound : ρ^2 ≤ μ.real univ * (Real.exp (1-n+3*d/2))^2 := by
    have right := g.trans (measureReal_mono (subset_univ _))
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < r^3),mul_comm h] at right
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ratio measureReal_nonneg)
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hh).mpr right
  have dist : ρ ≤ Real.sqrt (μ.real univ) * Real.exp (1-n+3*d/2) := by
    have p := Real.le_sqrt_of_sq_le bound
    rw [Real.sqrt_mul mass.le,Real.sqrt_sq (Real.exp_pos _).le] at p
    exact p
  rw [dist_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mem_closedBall.mp near).trans dist) (by norm_num)

end Matheron.Contact
