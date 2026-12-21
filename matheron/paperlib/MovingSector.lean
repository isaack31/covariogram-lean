import HighRays

/-! The sign of the imaginary frequency can be fixed without changing the
good scales or the norm of the transverse displacement. -/
open Set MeasureTheory Filter Metric Matheron.Contact
open scoped Topology RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Matheron.Liu

local notation "X" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (X →L[ℝ] ℂ)
variable {K : Set X} {g : V → ℂ} {b : C(X,ℝ)}

theorem small_tilt (hK : Body K) :
    ∀ᶠ u in 𝓝 (0 : V), ∀ x ∈ K, ‖u x‖ ≤ 1/8 := by
  obtain ⟨C,hC⟩ := hK.compact.exists_bound_of_continuousOn (continuous_id.continuousOn)
  have lim : Tendsto (fun u : V => ‖u‖ * C) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,norm_zero,zero_mul] using (tendsto_id : Tendsto (fun x : V => x) (𝓝 0) (𝓝 0)).norm.mul_const C
  filter_upwards [lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with u hu x hx
  exact (u.le_opNorm x).trans
    ((mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)).trans hu.le)

/-- The shifts can be fixed or moving. Only a uniform bound on the body
is needed for the estimate on the imaginary part. -/
theorem orient_zeros (hK : Body K) (div : TransformDivisor K g)
    (herm : ∀ z, g (bar z) = conj (g z)) {v : ℕ → V} {u : ℕ → X} {r : X} {w δ : ℕ → ℂ}
    (real : ∀ j, bar (v j) = v j) (hv : ∀ᶠ j in atTop, ∀ x ∈ K, ‖v j x‖ ≤ 1/8)
    (small : Tendsto δ atTop (𝓝 0)) (large : Tendsto (fun j => ‖w j‖) atTop atTop)
    (hz : ∀ j, g (v j + δ j • axis r + w j • axis (u j)) = 0) :
    ∃ a b : ℕ → ℂ, Tendsto b atTop (𝓝 0) ∧ Tendsto (fun j => (a j).im) atTop atTop ∧
      (∀ j, ‖a j‖ = ‖w j‖ ∧ g (v j + b j • axis r + a j • axis (u j)) = 0) ∧
      ∀ᶠ j in atTop, ‖w j‖ ≤ 513*(a j).im := by
  let z (j : ℕ) := v j + δ j • axis r
  have lim : Tendsto (fun j => δ j • axis r) atTop (𝓝 (0 : V)) := by
    have q : (0 : ℂ) • axis r = 0 := by ext1 x; exact zero_mul _
    simpa only [q] using small.smul_const (axis r)
  have bd : ∀ᶠ j in atTop, ‖w j‖ ≤ 513*|(w j).im| := by
    obtain ⟨_,_,prod⟩ := div
    filter_upwards [hv,lim.eventually (small_tilt hK)] with j a b
    refine (sector_six hK (z j) (u j) (w j) ?_ ?_).2
    · intro x hx
      exact (norm_add_le (v j x) ((δ j • axis r) x)).trans (by linarith [a x hx,b x hx])
    · unfold z
      rw [prod,hz,zero_mul]
  let flip (j : ℕ) (x : ℂ) := if 0 ≤ (w j).im then x else conj x
  have size (j : ℕ) (x : ℂ) : ‖flip j x‖ = ‖x‖ := by unfold flip; split <;> simp
  have sign (j : ℕ) : (flip j (w j)).im = |(w j).im| := by
    unfold flip
    split
    · exact (abs_of_nonneg (by assumption)).symm
    · exact (abs_of_neg (not_le.mp (by assumption))).symm
  have rise : Tendsto (fun j => (flip j (w j)).im) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [large.eventually (eventually_ge_atTop (513*M)),bd] with j hj h
    rw [sign]
    linarith
  refine ⟨fun j => flip j (w j),fun j => flip j (δ j),?_,rise,?_,?_⟩
  · exact squeeze_zero_norm' (.of_forall fun j => (size j (δ j)).le)
      (by simpa only [norm_zero] using small.norm)
  · intro j
    refine ⟨size j _,?_⟩
    change g (v j + flip j (δ j) • axis r + flip j (w j) • axis (u j)) = 0
    unfold flip
    split
    · exact hz j
    have e : v j + conj (δ j) • axis r + conj (w j) • axis (u j) =
        bar (z j + w j • axis (u j)) := by
      ext1 x
      have re : conj (v j x) = v j x := by rw [← bar_apply,real]
      change v j x + conj (δ j) * (⟪r,x⟫:ℂ) + conj (w j) * (⟪u j,x⟫:ℂ) =
        conj (v j x + δ j * (⟪r,x⟫:ℂ) + w j * (⟪u j,x⟫:ℂ))
      simp only [map_add,map_mul,re,Complex.conj_ofReal]
    change g (v j + conj (δ j) • axis r + conj (w j) • axis (u j)) = 0
    rw [e,herm]
    unfold z
    rw [hz,map_zero]
  · filter_upwards [bd] with j hj
    rw [sign]
    exact hj

/-- Normalize the sign independently at each zero. The real part of the
small transverse displacement may be absorbed into the real tilt. -/
theorem BandEscape.positive_on_patch
    (esc : BandEscape g b) (hK : Body K) (div : TransformDivisor K g)
    (herm : ∀ z, g (bar z) = conj (g z)) {l r : X}
    (span : ∀ i ∈ horizontal b, ∃ s t : ℂ, i = s • axis l + t • axis r)
    (hl : l ∈ (directions (summand b))ᗮ) (hr : r ∈ (directions (summand b))ᗮ)
    {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] (P : AngularPatch μ) {A R : ℝ}
    (ha : max 131072 (Real.exp 1) ≤ A) (hR : 2 ≤ R) :
    ∃ (v : ℕ → V) (y : ℕ → Y) (s t : ℕ → ℝ) (w δ : ℕ → ℂ),
      Tendsto v atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun j => (w j).im) atTop atTop ∧
      (∀ j, bar (v j) = v j ∧ y j ∈ P.F ∧ (j : ℝ) ≤ s j ∧ GoodScale μ A R (y j) (s j) ∧
        |t j - s j| ≤ 1 ∧ ‖w j‖ = Real.exp (t j) ∧
        g (v j + δ j • axis r + w j • axis (l + P.x (y j) • r)) = 0) ∧
      ∀ᶠ j in atTop, Real.exp (t j) ≤ 513*(w j).im := by
  obtain ⟨v,hv,real,_,fail⟩ := esc
  have dirs (t : ℝ) : ∃ u ∈ (directions (summand b))ᗮ, axis l + (t : ℂ) • axis r = axis u :=
    ⟨l + t • r,Submodule.add_mem _ hl (Submodule.smul_mem _ t hr),by rw [axis_scale,map_add]⟩
  obtain ⟨y,s,t,w,δ,small,large,hit⟩ := fail _ _ span dirs P ha hR
  let u (j : ℕ) := l + P.x (y j) • r
  have hz (j : ℕ) : g (v j + δ j • axis r + w j • axis (u j)) = 0 := by
    unfold u
    rw [add_comm,← add_assoc,map_add,← axis_scale]
    exact (hit j).2.2.2.2.2
  obtain ⟨a,d,hd,rise,hits,bd⟩ :=
    orient_zeros hK div herm real (hv.eventually (small_tilt hK)) small large hz
  have rad (j) := mem_sphere_zero_iff_norm.mp (hit j).2.2.2.2.1
  refine ⟨v,y,s,t,a,d,hv,hd,rise,fun j => ?_,?_⟩
  · obtain ⟨inside,lo,good,dist,_,_⟩ := hit j
    exact ⟨real j,inside,lo,good,dist,(hits j).1.trans (rad j),(hits j).2⟩
  · filter_upwards [bd] with j hj
    exact (rad j).symm.le.trans hj

end Matheron.Liu
