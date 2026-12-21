import PairedChords
import ChordAsymptotics

/-! A zero ratio of the two support increments kills the opposite chord
at every fixed positive depth. The nonzero profile at the large end
is tested by Abel regularization, including on the imaginary axis. -/
open Set Filter MeasureTheory Metric Matheron.Surface
open scoped Topology
noncomputable section
namespace Matheron.Contact
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {D : Set Plane} {n : Plane} {δ M : ℝ} {h l : ℕ → ℝ}
    {A : SideChart D n δ M} {B : SideChart D (-n) δ M}

private theorem small_dilate {u C ε : ℝ} (pe : 0 < ε) :
    ∃ v > (0:ℝ), (u/v) * chordEnvelope C v < ε := by
  obtain ⟨v,hv,big⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1-8/9)).eventually
      (eventually_gt_atTop (u*C/ε)))).exists
  have pv := zero_lt_one.trans_le hv
  rw [Real.rpow_sub pv,Real.rpow_one,div_lt_div_iff₀ pe (by positivity)] at big
  refine ⟨v,pv,?_⟩
  rw [chordEnvelope,max_eq_right (Real.one_le_rpow hv (by norm_num : (0:ℝ) ≤ 8/9)),
    div_mul_eq_mul_div,div_lt_iff₀ pv]
  linarith only [big]

theorem opposite_chord_zero (hD : Body D) (pd : 0 < δ)
    (shear : A.chart.q = B.chart.q) (flip : B.chart.e 0 = -A.chart.e 0)
    (ra : RegularPole D A.chart.p n)
    (comp : SupportRatio D A.chart.p B.chart.p n 0)
    (ph : ∀ i, 0 < h i) (pl : ∀ i, 0 < l i) (small : Tendsto h atTop (𝓝 0))
    {L : ℝ → ℝ} {C : ℝ}
    (lim : ∀ v > 0, L v ≤ chordEnvelope C v ∧
      Tendsto (fun j => rescaledChord D n (h j) (l j) v) atTop (𝓝 (L v))) :
    ∀ u > 0, Tendsto (fun j => rescaledChord D (-n) (h j) (l j) u) atTop (𝓝 0) := by
  intro u pu
  have late (v : ℝ) (pv : 0 < v) : Tendsto (fun j => h j*v) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using small.mul_const v,
      .of_forall fun j => mul_pos (ph j) pv⟩
  have depth (v : ℝ) (pv : 0 < v) : ∀ᶠ j in atTop, h j*v ∈ Ioc (0:ℝ) δ :=
    (late v pv).eventually (Ioc_mem_nhdsGT pd)
  apply Metric.tendsto_nhds.mpr
  intro ε pe
  obtain ⟨v,pv,bound⟩ := small_dilate (u := u) (C := C) pe
  have pb := div_pos pu pv
  have cmp := support_chord_upper hD pd shear flip ra comp pb pb
  have less := (mul_le_mul_of_nonneg_left (lim v pv).1 pb.le).trans_lt bound
  filter_upwards [depth u pu,depth v pv,(late v pv).eventually cmp,
    ((lim v pv).2.const_mul (u/v)).eventually (gt_mem_nhds less)] with j hu hv both up
  rw [show (u/v)*(h j*v) = h j*u by field_simp] at both
  obtain ⟨lo,hi,_,_,_,width⟩ := B.ends _ hu
  rw [Real.dist_eq,sub_zero,rescaledChord,← width,
    abs_of_nonneg (div_nonneg (add_nonneg lo hi) (pl j).le)]
  refine lt_of_le_of_lt ?_ up
  change _ ≤ u/v * (chordDiameter D n (h j*v) / l j)
  rw [← (A.ends _ hv).2.2.2.2.2,← mul_div_assoc,mul_add]
  exact div_le_div_of_nonneg_right (add_le_add both.1 both.2) (pl j).le

/-- A fixed normal suffices. The small damping is chosen first, then
the lower estimate holds for every sufficiently late frequency. -/
theorem one_pole_profile (hD : Body D) {U R b c : ℝ}
    (pU : 0 < U) (hR : 2 ≤ R) (pb : 0 < b) (pc : 0 < c)
    (gap : 4*(1+c) < R*((1/8)*min (1/U) b)) (hn : ‖n‖ = 1)
    (pd : 0 < δ) (shear : A.chart.q = B.chart.q) (flip : B.chart.e 0 = -A.chart.e 0)
    (ra : RegularPole D A.chart.p n)
    {escape : Prop} (comp : SupportRatio D A.chart.p B.chart.p n 0 ∨ escape)
    {s : ℕ → ℝ} (big : Tendsto s atTop atTop)
    (good : ∀ᶠ j in atTop, GoodScale (surface (body hD)) U R n (s j) ∧
       b*Real.exp (-s j) ≤ h j ∧ h j ≤ c*Real.exp (-s j)) :
    ∃ (k : ℕ → ℕ) (l : ℕ → ℝ) (P : CurvatureProfile),
      StrictMono k ∧ (∀ j, 0 < l j ∧ ∃ r > (0:ℝ), r*l j = Real.exp (-(s (k j))) ∧
        (surface (body hD)).real (ball n r) ≤ l j ∧
        l j ≤ (surface (body hD)).real (closedBall n r)) ∧
      (∀ u > 0, Tendsto (fun j => rescaledChord D n (h (k j)) (l j) u) atTop (𝓝 (P.height u))) ∧
      ((∀ u > 0, Tendsto (fun j => rescaledChord D (-n) (h (k j)) (l j) u) atTop (𝓝 0)) ∨ escape) ∧
      ∀ z : ℂ, 0 ≤ z.re → 0 < ‖z‖ → ‖z‖ ≤ 1 →
        ∃ ε > (0:ℝ), ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop,
          ε < ‖normalizedLaplace (rescaledChord D n (h (k j)) (l j)) (z+ρ)‖ := by
  obtain ⟨C,s₀,_,get⟩ := good_chord_profile hD pU hR pb pc gap
  obtain ⟨N,tail⟩ := eventually_atTop.mp ((big.eventually (eventually_ge_atTop s₀)).and good)
  let t (j : ℕ) := j + N
  have mono : StrictMono t := fun _ _ lt => Nat.add_lt_add_right lt N
  have late j := tail (t j) (Nat.le_add_left _ _)
  have hi := big.comp mono.tendsto_atTop
  obtain ⟨r,w,φ,P,str,_,scale,lim,_,_,bound⟩ := get (fun _ => n) (s ∘ t)
    (h ∘ t) hi (fun _ => hn) (fun j => (late j).1) (fun j => (late j).2.1)
    (fun j => (late j).2.2.1) (fun j => (late j).2.2.2)
  let k := t ∘ φ
  have ph j := (mul_pos pb (Real.exp_pos _)).trans_le (late j).2.2.1
  have zero : Tendsto (h ∘ t) atTop (𝓝 0) := by
    have top : Tendsto (fun i => c * Real.exp (-(s ∘ t) i)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hi).const_mul c
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds top
      (fun j => (ph j).le) (fun j => (late j).2.2.2)
  have opp := comp.imp_left fun zeroRatio =>
    opposite_chord_zero hD pd shear flip ra zeroRatio
      (h := h ∘ k) (l := w ∘ φ) (fun _ => ph _) (fun _ => (scale _).2.1)
      (zero.comp str.tendsto_atTop) (L := P.height) (C := C) lim
  refine ⟨k,w ∘ φ,P,mono.comp str,
    fun j => ⟨(scale _).2.1,r (φ j),(scale _).1,(scale _).2.2⟩,
    fun u pu => (lim u pu).2,opp,?_⟩
  intro z hz pz sz
  have nz : 0 < ‖P.transform z‖ := by
    have a := (mul_pos (sq_pos_of_pos (CurvatureProfile.bend_gap hR gap))
      (sq_pos_of_pos pz)).trans_le (bound z hz sz)
    exact pos_of_mul_pos_right a (by positivity)
  have close := (P.abel hz sz).norm.eventually (lt_mem_nhds (half_lt_self nz))
  refine ⟨_,half_pos nz,?_⟩
  filter_upwards [close,self_mem_nhdsWithin] with ρ hρ pρ
  have pr : 0 < (z+(ρ:ℂ)).re := by
    rw [Complex.add_re,Complex.ofReal_re]
    exact add_pos_of_nonneg_of_pos hz pρ
  let F (i : ℕ) := rescaledChord D n (h (k i)) (w (φ i))
  have meas (i : ℕ) : Measurable (F i) :=
    ((chord_semicontinuous hD.compact n).measurable.comp
      (measurable_const.mul measurable_id)).div_const _
  obtain ⟨D₀,pc₀,up⟩ := balanced_growth hD pU pc
  have bd (i) (u : ℝ) (pu : 0 < u) : F i u ∈ Icc 0 (chordEnvelope D₀ u) := by
    obtain ⟨pr',pl,e,m,v⟩ := scale (φ i)
    exact up hn (late (φ i)).2.1 pr' pl e m v (ph _) (late (φ i)).2.2.2 u pu
  have conv := laplace_convergence pc₀ meas bd (L := P.height) (fun u pu => (lim u pu).2)
    tendsto_const_nhds pr
  exact conv.norm.eventually (lt_mem_nhds hρ)

end Matheron.Contact
