import OrderedMeans
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! The closed disk parametrizes the sphere with its boundary sent to
infinity. For positive radii the projective kernel is continuous even
at that boundary. Exponentiating the means allows the value zero for
a vanishing reciprocal product, without assigning a logarithm to zero. -/
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
noncomputable section
namespace Matheron.Contact

abbrev PoleDisk := ↥(closedBall (0:ℂ) 1)

def height (w : PoleDisk) := Real.sqrt (1 - ‖(w:ℂ)‖^2)

def projectPole (w : PoleDisk) : ℂ ⊕ Unit :=
  if height w = 0 then Sum.inr () else Sum.inl ((w:ℂ) / (height w:ℂ))

def diskKernel (z : ℂ) (r : ℝ) (w : PoleDisk) :=
  Real.log (max (r * height w) ‖z * (height w:ℂ) - (w:ℂ)‖)

theorem height_sq (w : PoleDisk) : height w ^ 2 + ‖(w:ℂ)‖^2 = 1 := by
  have hw := mem_closedBall_zero_iff.mp w.property
  unfold height
  rw [Real.sq_sqrt (by nlinarith [norm_nonneg (w:ℂ)])]
  ring

theorem projectPole_measurable : Measurable projectPole := by
  unfold projectPole height
  refine Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
    measurable_const (measurable_inl.comp ?_)
  fun_prop

theorem diskKernel_pos (z : ℂ) {r : ℝ} (hr : 0 < r) (w : PoleDisk) :
    max (r * height w) ‖z * (height w:ℂ) - (w:ℂ)‖ ≠ 0 := by
  have p : 0 ≤ height w := Real.sqrt_nonneg _
  rcases p.eq_or_lt with h|h
  · have one : ‖(w:ℂ)‖ = 1 := by nlinarith [height_sq w,norm_nonneg (w:ℂ)]
    simp [← h,one]
  · exact (lt_of_lt_of_le (mul_pos hr h) (le_max_left _ _)).ne'

theorem diskKernel_joint {r : ℝ} (hr : 0 < r) :
    Continuous (Function.uncurry (fun z : ℂ => diskKernel z r)) := by
  have hc : Continuous height := by unfold height; fun_prop
  unfold Function.uncurry diskKernel
  exact Continuous.log (by fun_prop) fun p => diskKernel_pos p.1 hr p.2

theorem diskKernel_eq (z : ℂ) {r : ℝ} (hr : 0 < r) (w : PoleDisk) :
    diskKernel z r w = poleKernel z r (projectPole w) := by
  have p : 0 ≤ height w := Real.sqrt_nonneg _
  unfold diskKernel projectPole
  split
  next h =>
    have one : ‖(w:ℂ)‖ = 1 := by nlinarith [height_sq w,norm_nonneg (w:ℂ)]
    simp [h,one,poleKernel]
  next h =>
    have hp : 0 < height w := p.lt_of_ne (Ne.symm h)
    have nz := Complex.ofReal_ne_zero.mpr h
    simp only [poleKernel,Sum.elim_inl,dist_eq_norm,norm_div,Complex.norm_real,
      Real.norm_of_nonneg p]
    have root : Real.sqrt (1 + (‖(w:ℂ)‖ / height w)^2) = (height w)⁻¹ := by
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
      field_simp
      nlinarith [height_sq w]
    rw [root,← Real.log_div (ne_of_gt (hr.trans_le (le_max_left _ _))) (by positivity),
      div_inv_eq_mul,max_mul_of_nonneg _ _ p]
    have e : ‖z - (w:ℂ) / (height w:ℂ)‖ * height w = ‖z * (height w:ℂ) - (w:ℂ)‖ := by
      conv_rhs => rw [← div_mul_cancel₀ (w:ℂ) nz,← sub_mul,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg p]
    rw [e]

abbrev DiskData := ℝ × FiniteMeasure PoleDisk

def diskIntegral (z : ℂ) (r : ℝ) (m : FiniteMeasure PoleDisk) :=
  ∫ w, diskKernel z r w ∂(m : Measure PoleDisk)

def diskMean (z : ℂ) (j : ℕ) (p : DiskData) :=
  Real.exp (p.1 + diskIntegral z (Real.exp (-(j:ℝ))) p.2)

theorem diskKernel_cont (z : ℂ) {r : ℝ} (hr : 0 < r) : Continuous (diskKernel z r) := by
  have hc : Continuous height := by unfold height; fun_prop
  exact Continuous.log (by fun_prop) (diskKernel_pos z hr)

theorem diskIntegral_cont (z : ℂ) {r : ℝ} (hr : 0 < r) : Continuous (diskIntegral z r) := by
  rw [continuous_iff_continuousAt]
  intro m
  have hi : Tendsto (id : FiniteMeasure PoleDisk → FiniteMeasure PoleDisk)
      (𝓝 m) (𝓝 m) := tendsto_id
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hi
    (BoundedContinuousFunction.mkOfCompact
      ⟨diskKernel z r,diskKernel_cont z hr⟩)

theorem diskMean_data (z : ℂ) (j : ℕ) : Continuous (diskMean z j) :=
  Real.continuous_exp.comp (continuous_fst.add
    ((diskIntegral_cont z (Real.exp_pos _)).comp continuous_snd))

theorem diskMean_center (j : ℕ) (p : DiskData) : Continuous (fun z => diskMean z j p) := by
  have ci : Continuous (fun z => diskIntegral z (Real.exp (-(j:ℝ))) p.2) := by
    simpa only [Measure.restrict_univ,diskIntegral] using
      continuous_parametric_integral_of_continuous (μ := (p.2 : Measure PoleDisk))
        (diskKernel_joint (Real.exp_pos (-(j:ℝ)))) isCompact_univ
  exact Real.continuous_exp.comp ((continuous_const (y := p.1)).add ci)

/-- At each rank one sequence works for all centres on the dense
set. The upper estimate is only required for small positive radii.
The mass includes all missing degree at infinity. -/
structure MeanTests (k : ℕ) (W : ℂ → ℝ) where
  data : ℕ → DiskData
  mass : ∀ n, (data n).2.mass = (k:ℝ≥0)
  D : Set ℂ
  dense : Dense D
  positive : ∃ z ∈ D, 0 < W z
  cont : Continuous W
  lower : ∀ z ∈ D, ∀ j u, u < W z → ∀ᶠ n in atTop, u ≤ diskMean z j (data n)
  upper : ∀ z u, W z < u → ∀ᶠ j in atTop, ∀ᶠ n in atTop, diskMean z j (data n) ≤ u

variable {k : ℕ} {W : ℂ → ℝ} (A : MeanTests k W)

theorem MeanTests.cluster (A : MeanTests k W) :
    ∃ p : DiskData, p.2.mass = (k:ℝ≥0) ∧ MapClusterPt p atTop A.data := by
  obtain ⟨z,hz,hpos⟩ := A.positive
  obtain ⟨j,hj⟩ := (A.upper z _ (lt_add_one _)).exists
  have co := isCompact_setOfPred_finiteMeasure_eq_of_compactSpace PoleDisk (k:ℝ≥0)
  obtain ⟨B,hB⟩ := co.exists_bound_of_continuousOn
    (diskIntegral_cont z (Real.exp_pos (-(j:ℝ)))).continuousOn
  let R := Icc (Real.log (W z / 2) - B) (Real.log (W z + 1) + B)
  have bd : ∀ᶠ n in atTop, A.data n ∈ R ×ˢ {m : FiniteMeasure PoleDisk | m.mass = (k:ℝ≥0)} := by
    filter_upwards [A.lower z hz j _ (half_lt_self hpos),hj] with n lo hi
    have q := hB (A.data n).2 (A.mass n)
    rw [Real.norm_eq_abs,abs_le] at q
    have low := Real.log_le_log (half_pos hpos) lo
    have up := Real.log_le_log (Real.exp_pos _) hi
    unfold diskMean at low
    rw [Real.log_exp] at low up
    exact ⟨⟨by linarith only [low,q.2],by linarith only [up,q.1]⟩,A.mass n⟩
  obtain ⟨p,hp,h⟩ := (isCompact_Icc.prod co).exists_mapClusterPt_of_frequently bd.frequently
  exact ⟨p,hp.2,h⟩

theorem MeanTests.recover {p : DiskData} (h : MapClusterPt p atTop A.data) (z : ℂ) :
    Tendsto (fun j => diskMean z j p) atTop (𝓝 (W z)) := by
  let F := 𝓝 p ⊓ Filter.map A.data atTop
  have : F.NeBot := h.clusterPt.neBot
  have cont (x : ℂ) (j : ℕ) : Tendsto (diskMean x j) F (𝓝 (diskMean x j p)) :=
    (diskMean_data x j).continuousAt.tendsto.mono_left inf_le_left
  have lo (j : ℕ) : W z ≤ diskMean z j p := by
    refine closure_minimal ?_ (isClosed_le A.cont (diskMean_center j p)) (A.dense z)
    intro x hx
    change W x ≤ diskMean x j p
    apply le_of_forall_lt_imp_le_of_dense
    intro u hu
    apply ge_of_tendsto (cont x j)
    exact (show ∀ᶠ q in Filter.map A.data atTop, u ≤ diskMean x j q from
      eventually_map.mpr (A.lower x hx j u hu)).filter_mono inf_le_right
  refine tendsto_order.mpr ⟨fun u hu => Eventually.of_forall fun j => hu.trans_le (lo j),?_⟩
  intro u hu
  obtain ⟨v,hv,vu⟩ := exists_between hu
  filter_upwards [A.upper z v hv] with j hj
  refine lt_of_le_of_lt (le_of_tendsto (cont z j) ?_) vu
  exact (show ∀ᶠ q in Filter.map A.data atTop, diskMean z j q ≤ v from
    eventually_map.mpr hj).filter_mono inf_le_right

theorem MeanTests.representation (A : MeanTests k W) :
    ∃ (ν : Measure (ℂ ⊕ Unit)) (a : ℝ), ν univ = (k:ℝ≥0∞) ∧
      ∀ z, Integrable (poleKernel z 0) ν → (∀ᵐ w ∂ν, w ≠ Sum.inl z) →
        W z = Real.exp (a + ∫ w, poleKernel z 0 w ∂ν) := by
  obtain ⟨p,hp,h⟩ := A.cluster
  let ν := (p.2 : Measure PoleDisk).map projectPole
  refine ⟨ν,p.1,?_,?_⟩
  · unfold ν
    rw [Measure.map_apply projectPole_measurable MeasurableSet.univ,preimage_univ,
      ← FiniteMeasure.ennreal_mass,hp,ENNReal.coe_natCast]
  · intro z int off
    let δ (j : ℕ) := Real.exp (-(j:ℝ))
    have pos (j : ℕ) : 0 < δ j := Real.exp_pos _
    have top (j : ℕ) : δ j ≤ δ 0 := by
      simp [δ]
    have lim : Tendsto δ atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have hlim := (tendsto_const_nhds (x := p.1)).add (poleKernel_limit pos top lim int off)
    refine tendsto_nhds_unique (A.recover h z) (hlim.rexp.congr' ?_)
    refine Eventually.of_forall fun j => ?_
    dsimp only [diskMean,diskIntegral,δ,ν]
    rw [integral_map projectPole_measurable.aemeasurable
      (integrable_poleKernel ν z (pos j)).aestronglyMeasurable]
    rw [show diskKernel z (Real.exp (-(j:ℝ))) = (fun w => poleKernel z (δ j) (projectPole w))
      from funext (diskKernel_eq z (pos j))]

/-- W k is intended to be the product of the k largest reciprocal
zero moduli, taken to be zero when there are fewer than k zeros. -/
def ProjectiveTests (N : ℂ → ℝ → ℝ) : Prop :=
  ∃ W : ℕ → ℂ → ℝ, (∀ k, Nonempty (MeanTests k (W k))) ∧
    ∀ z, (∀ k, 0 < W k z) → ∀ (k : ℕ) (s : ℝ),
      W k z ≤ Real.exp s * W (k+1) z ↔ (k:ℝ)+1 ≤ N z s

theorem ProjectiveTests.model {N : ℂ → ℝ → ℝ} (h : ProjectiveTests N) :
    Nonempty (PoleModel N) := by
  obtain ⟨W,test,crit⟩ := h
  choose ν a mass mean using fun k => (test k).some.representation
  refine ⟨⟨ν,a,mass,?_⟩⟩
  intro z reg k s
  have eq (j : ℕ) : W j z = Real.exp (poleValue ν a z j) := mean j z (reg j).1 (reg j).2
  have pos (j : ℕ) : 0 < W j z := by rw [eq]; exact Real.exp_pos _
  rw [← crit z pos,eq,eq,← Real.exp_add,Real.exp_le_exp,sub_le_iff_le_add]

end Matheron.Contact
