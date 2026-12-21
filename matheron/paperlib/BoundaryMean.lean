import DensityWeights

/-! A one-dimensional Lebesgue point controls the signed deficit on
a sheared box. No pointwise lower limit on all fibres is required. -/
open Set MeasureTheory Real Filter
open scoped Topology Pointwise
noncomputable section
namespace Matheron.Contact.Tangential

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)

theorem sec4_lower {K : Set (X × Y)} (k : IsCompact K) (cv : Convex ℝ K)
    (x : X) {y : X} {v : Y} (hy : (y,v) ∈ K) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (1-4*t) * volume.real (sec4 K x) ≤ volume.real (sec4 K ((1-t) • x + t • y)) := by
  have p := sub_nonneg.mpr ht.2
  have sub : (t • v) +ᵥ ((1-t) • sec4 K x) ⊆ sec4 K ((1-t) • x + t • y) := by
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    change ((1-t) • x + t • y, t • v + (1-t) • u) ∈ K
    rw [add_comm (t • v)]
    exact cv (show (x,u) ∈ K from hu) hy p ht.1 (sub_add_cancel _ _)
  have m := measureReal_mono (μ := volume) sub (sec4_compact k _).measure_lt_top.ne
  rw [measureReal_def,measure_vadd,Measure.addHaar_smul_of_nonneg volume p,
    finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg p _)] at m
  have b : 1 - 4*t ≤ (1-t)^4 := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -t by linarith [ht.2]) 4
  exact (mul_le_mul_of_nonneg_right b measureReal_nonneg).trans m

structure BoundaryMean (e : ℝ → ℝ) : Prop where
  measurable : Measurable e
  nonneg : ∀ x, 0 ≤ e x
  bounded : ∃ B, ∀ x, e x ≤ B
  mean : ∀ δ > 0, ∀ᶠ l in 𝓝[>] (0:ℝ), (∫ x in Icc (-l) l, e x) ≤ δ*l

variable {e : ℝ → ℝ} {M l c : ℝ}

private theorem BoundaryMean.int (h : BoundaryMean e) {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} {A : Set Z} (fin : μ A ≠ ⊤) {P : Z → ℝ} (mp : Measurable P) :
    IntegrableOn (fun z => e (P z)) A μ := by
  obtain ⟨B,hB⟩ := h.bounded
  exact (integrableOn_const (C := B) fin).mono'
    (h.measurable.comp mp).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (h.nonneg _)]
      exact hB _)

private theorem BoundaryMean.row (h : BoundaryMean e) (hm : 0 < M) (pl : 0 < l)
    (hc : |c| ≤ l*M) :
    (∫ x in Icc (-M) M, e (l*x+c)) ≤ l⁻¹ * ∫ x in Icc (-(2*M*l)) (2*M*l), e x := by
  have x := abs_le.mp hc
  have sub : Ioc (l*(-M)+c) (l*M+c) ⊆ Icc (-(2*M*l)) (2*M*l) :=
    fun z hz => ⟨by linarith [x.1,hz.1],by linarith [x.2,hz.2]⟩
  have int : IntegrableOn e (Icc (-(2*M*l)) (2*M*l)) :=
    h.int isCompact_Icc.measure_lt_top.ne measurable_id
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -M ≤ M),
    intervalIntegral.integral_comp_mul_add e pl.ne',smul_eq_mul,
    intervalIntegral.integral_of_le (by nlinarith : l*(-M)+c ≤ l*M+c)]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set int
    (Eventually.of_forall fun z => h.nonneg z) (Eventually.of_forall fun _ hz => sub hz))
    (by positivity)

variable {K : Set (X × Y)} {P : Base → X} {S : Set Base}

theorem BoundaryMean.estimate (h : BoundaryMean e) (hm : 0 < M) (pl : 0 < l)
    (k : IsCompact K) (x : X) (mp : Measurable P) (ms : MeasurableSet S)
    {s : ℝ → ℝ} (m : Measurable s) (shift : ∀ y ∈ Icc 0 M, |s y| ≤ l*M)
    {δ : ℝ} (d : 0 ≤ δ)
    (mean : (∫ x in Icc (-(2*M*l)) (2*M*l), e x) ≤ δ*(2*M*l))
    (low : ∀ z ∈ box M ∩ S, volume.real (sec4 K x) - volume.real (sec4 K (P z)) ≤
      e (l*z.1+s z.2) + δ) :
    deficit K x P M S ≤ M*(δ*(2*M)) + volume.real (box M)*δ := by
  let f (z : Base) := e (l*z.1+s z.2)
  have int : IntegrableOn f (box M) :=
    h.int (compact_box M).measure_lt_top.ne
      ((measurable_const.mul measurable_fst).add (m.comp measurable_snd))
  have con : IntegrableOn (fun _ : Base => δ) (box M) :=
    integrableOn_const (compact_box M).measure_lt_top.ne
  have up : (∫ z in box M, f z) ≤ M*(δ*(2*M)) := by
    unfold IntegrableOn at int
    rw [box,Measure.volume_eq_prod,← Measure.prod_restrict] at int ⊢
    rw [integral_prod_symm _ int]
    have cc : IntegrableOn (fun _ : ℝ => δ*(2*M)) (Icc 0 M) :=
      integrableOn_const isCompact_Icc.measure_lt_top.ne
    refine (setIntegral_mono_on int.integral_prod_right cc measurableSet_Icc
      (fun y hy => (h.row hm pl (shift y hy)).trans
        ((mul_le_mul_of_nonneg_left mean (inv_nonneg.mpr pl.le)).trans
          (le_of_eq (by field_simp))))).trans ?_
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le hm.le,sub_zero]
  have sum : IntegrableOn (fun z => f z+δ) (box M) := int.add con
  refine (setIntegral_mono_on (deficit_integrable k x mp M S) (sum.mono_set inter_subset_left)
    ((compact_box M).measurableSet.inter ms) low).trans ?_
  refine (setIntegral_mono_set (s := box M ∩ S) sum (Eventually.of_forall fun z => add_nonneg (h.nonneg _) d)
    (Eventually.of_forall fun _ hz => hz.1)).trans ?_
  rw [integral_add int con,setIntegral_const,smul_eq_mul]
  exact add_le_add up le_rfl

/-- The boundary parametrization uses the oriented tangent of this end.
The shear may depend on the height, but not on the tangent coordinate. -/
def Interpolates (K : Set (X × Y)) (γ : ℝ → X) (w : ℕ → ℝ)
    (P : ℕ → Base → X) (D : ℕ → Set Base) :=
  ∀ M > 0, ∀ η > 0, ∀ᶠ j in atTop, ∃ s : ℝ → ℝ, Measurable s ∧
    (∀ y ∈ Icc 0 M, |s y| ≤ w j*M) ∧ ∀ z ∈ box M ∩ D j,
    ∃ (y : X) (v : Y) (t : ℝ), (y,v) ∈ K ∧ t ∈ Icc (0:ℝ) 1 ∧ t ≤ η ∧
      P j z = (1-t) • γ (w j*z.1+s z.2) + t • y

def boundaryError (K : Set (X × Y)) (x : X) (γ : ℝ → X) (u : ℝ) :=
  |volume.real (sec4 K x) - volume.real (sec4 K (γ u))|

theorem deficit_of_boundary (k : IsCompact K) (cv : Convex ℝ K) (x : X)
    {γ : ℝ → X} (h : BoundaryMean (boundaryError K x γ)) {w : ℕ → ℝ}
    (thin : Tendsto w atTop (𝓝[>] 0)) {P : ℕ → Base → X} {D : ℕ → Set Base}
    (mp : ∀ j, Measurable (P j)) (ms : ∀ j, MeasurableSet (D j))
    (geom : Interpolates K γ w P D) (M : ℝ) (hm : 0 < M) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, deficit K x (P j) M (D j) ≤ ε := by
  let B := volume.real (Prod.snd '' K)
  have nn : 0 ≤ B := measureReal_nonneg
  have sm : ∀ᶠ δ : ℝ in 𝓝[>] 0, M*(δ*(2*M)) + volume.real (box M)*δ < ε := by
    have ct : Continuous (fun δ : ℝ => M*(δ*(2*M)) + volume.real (box M)*δ) := by fun_prop
    exact ct.continuousWithinAt.eventually (gt_mem_nhds (by simpa using he))
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,pd,small⟩ := (pos.and sm).exists
  have pw := thin.eventually pos
  have scale : Tendsto (fun j => 2*M*w j) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (tendsto_nhdsWithin_iff.mp thin).1.const_mul (2*M),
      pw.mono fun j hj => show 0 < 2*M*w j by positivity⟩
  filter_upwards [pw,scale.eventually (h.mean δ pd),geom M hm (δ/(4*B+1)) (by positivity)]
    with j pj av loc
  obtain ⟨s,m,b,g⟩ := loc
  refine le_trans (h.estimate hm pj k x (mp j) (ms j) m b pd.le av ?_) small.le
  intro z hz
  obtain ⟨y,v,t,hy,pt,lt,eq⟩ := g z hz
  let a := γ (w j*z.1+s z.2)
  have bound : volume.real (sec4 K a) ≤ B := measureReal_mono
    (show sec4 K a ⊆ Prod.snd '' K from fun u hu => ⟨(a,u),hu,rfl⟩)
    (k.image continuous_snd).measure_lt_top.ne
  have loss : t*(4*B+1) ≤ δ := (le_div_iff₀ (by positivity)).mp lt
  rw [eq,boundaryError]
  change volume.real (sec4 K x) - volume.real (sec4 K ((1-t) • a + t • y)) ≤
    |volume.real (sec4 K x) - volume.real (sec4 K a)| + δ
  linarith only [sec4_lower k cv a hy pt,loss,pt.1,
    mul_le_mul_of_nonneg_left bound pt.1,
    le_abs_self (volume.real (sec4 K x) - volume.real (sec4 K a))]

end Matheron.Contact.Tangential
