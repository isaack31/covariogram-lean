import DepthLaw

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Surface
open Tails
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
variable {K : Set (EuclideanSpace ℝ (Fin n))} {hK : Body K}

namespace BoundaryFrame
variable (B : BoundaryFrame hK)

/-- Half of each sign part compensates for adding its mirror image. -/
def portion (b : Bool) (x : ℝ) := max (if b then x else -x) 0 / 2

theorem portion_sub (x : ℝ) : 2 * portion true x - 2 * portion false x = x := by
  rcases le_total 0 x with h|h
  · simp [portion,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    ring
  · simp [portion,max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring

theorem portion_nonneg (b : Bool) (x : ℝ) : 0 ≤ portion b x :=
  div_nonneg (le_max_right _ _) (by norm_num)

theorem portion_bounds (b : Bool) {w : ℝ} (hw : 0 ≤ w) (h1 : w ≤ 1) (x : ℝ) :
    portion b (w*x) ≤ w * (1 + x^2) ∧ portion b (w*x)^2 ≤ w * (1 + x^2) := by
  have le : portion b (w*x) ≤ w * |x| := by
    have a : max (if b then w*x else -(w*x)) 0 ≤ w * |x| := by
      rw [show w * |x| = |w*x| by rw [abs_mul,abs_of_nonneg hw]]
      exact max_le (by split <;> first | exact le_abs_self _ | exact neg_le_abs _) (abs_nonneg _)
    exact (half_le_self (le_max_right _ _)).trans a
  refine ⟨le.trans (mul_le_mul_of_nonneg_left ?_ hw),?_⟩
  · nlinarith [sq_nonneg (|x|-1),sq_abs x]
  · have s := pow_le_pow_left₀ (portion_nonneg _ _) le 2
    rw [mul_pow,sq_abs] at s
    have q := mul_le_of_le_one_right hw h1
    exact s.trans ((mul_le_mul_of_nonneg_right (show w^2 ≤ w by rwa [sq]) (sq_nonneg x)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hw))

theorem lift_set_integral {g : S × ℝ → ℝ} {u : Lp ℝ 2 B.reference.law}
    (eq : (u : S × ℝ → ℝ) =ᵐ[B.reference.law] (fun z => envelope z.2 * g z))
    {s : Set (S × ℝ)} (ms : MeasurableSet s) :
    (∫ z in s, u z ∂B.reference.law) = ∫ z in s, g z ∂B.depths := by
  rw [integral_congr_ae (ae_restrict_of_ae eq)]
  change (∫ z in s, envelope z.2 * g z ∂B.depths.withDensity inverseWeight) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul inverseWeight_meas
    (.of_forall fun _ => ENNReal.ofReal_lt_top) _ ms]
  apply integral_congr_ae
  filter_upwards with z
  rw [inverseWeight_real,smul_eq_mul,inv_mul_cancel_left₀ (envelope_pos _).ne']

/-- Both signs are combined before changing measure. All square
integrable tests, including the windows and the kernels, use this identity. -/
theorem lift_pairing {f φ : S × ℝ → ℝ} {u : Bool → Lp ℝ 2 B.reference.law}
    (eq : ∀ b, (u b : S × ℝ → ℝ) =ᵐ[B.reference.law]
      (fun z => envelope z.2 * portion b (f z)))
    (test : MemLp φ 2 B.reference.law) :
    (2 * ∫ z, φ z * u true z ∂B.reference.law) -
      (2 * ∫ z, φ z * u false z ∂B.reference.law) = ∫ z, φ z * f z ∂B.depths := by
  have i (b) : Integrable (fun z => φ z * u b z) B.reference.law :=
    test.integrable_mul (Lp.memLp (u b))
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub ((i true).const_mul _) ((i false).const_mul _)]
  trans ∫ z, envelope z.2 * (φ z * f z) ∂B.reference.law
  · apply integral_congr_ae
    filter_upwards [eq true,eq false] with z hp hn
    rw [hp,hn]
    linear_combination envelope z.2 * φ z * portion_sub (f z)
  · change (∫ z, envelope z.2 * (φ z * f z) ∂B.depths.withDensity inverseWeight) = _
    rw [integral_withDensity_eq_integral_toReal_smul inverseWeight_meas
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with z
    rw [inverseWeight_real,smul_eq_mul,inv_mul_cancel_left₀ (envelope_pos _).ne']

variable {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {D : C(EuclideanSpace ℝ (Fin n),EuclideanSpace ℝ (Fin n))}


/-- Both the mass and the square of a sign part are bounded by the
same shell integrand. The estimate is independent of the ray and scale. -/
theorem sign_control {F : PhysicalField K p D} (h : F.LayerControl hK) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ i b,
      let g := fun z => portion b (B.sample t (F.X i) z)
      ∀ T : ℝ, 0 ≤ T →
        (∫⁻ z in {z : S × ℝ | z.2 < T}, ENNReal.ofReal (g z) ∂B.depths) ≤ ENNReal.ofReal (C*T) ∧
        (∫⁻ z in {z : S × ℝ | z.2 < T}, ENNReal.ofReal (g z ^ 2) ∂B.depths) ≤ ENNReal.ofReal (C*T) := by
  obtain ⟨_,C,_,hc,s⟩ := h
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.compact.measure_lt_top.ne
  let f := fun x => 1 + ∑ j, F.X j x ^ 2
  have l (j) := (Lp.memLp (F.X j)).integrable_sq
  have major : IntegrableOn f K volume :=
    (integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ (fun j _ => l j))
  have m : Measurable f := by
    have ms (i) := (Lp.stronglyMeasurable (F.X i)).measurable
    unfold f
    fun_prop
  have pf (x) : 0 ≤ f x := by unfold f; positivity
  refine ⟨C,hc,fun t ht i b => ?_⟩
  intro g T hT
  rcases hT.eq_or_lt with rfl|hT
  · rw [B.depth_restrict]
    simp
  have a : ∀ᵐ z ∂B.depths, 0 < z.2 := Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem measurableSet_Ioi)
  have both : ∀ᵐ z ∂B.depths, g z ≤ B.weight t z * f (B.depthPoint t z) ∧
      g z ^ 2 ≤ B.weight t z * f (B.depthPoint t z) := by
    filter_upwards [a] with z hz
    have le : 1 + F.X i (B.depthPoint t z) ^ 2 ≤ f (B.depthPoint t z) :=
      add_le_add_right (Finset.single_le_sum (f := fun j => F.X j (B.depthPoint t z) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) _
    have up := mul_le_mul_of_nonneg_left le (B.weight_nonneg t z)
    have h' := portion_bounds b (B.weight_nonneg t z) (B.weight_le_one ht hz)
      (F.X i (B.depthPoint t z))
    exact ⟨h'.1.trans up,h'.2.trans up⟩
  exact ⟨B.slab_bound hn ht m pf major (s _ (mul_pos ht hT)).2 (both.mono fun _ e => e.1),
    B.slab_bound hn ht m pf major (s _ (mul_pos ht hT)).2 (both.mono fun _ e => e.2)⟩

def Represents (X : Fin n → V → ℝ) (t : ℝ) (u : B.reference.Samples) : Prop :=
  ∀ i b, (u (i,b) : S × ℝ → ℝ) =ᵐ[B.reference.law]
    (fun z => envelope z.2 * portion b (B.sample t (X i) z))

theorem samples {F : PhysicalField K p D} (h : F.LayerControl hK) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∃ u : B.reference.Samples,
      B.reference.Control C u ∧ B.Represents (fun i => F.X i) t u := by
  obtain ⟨C,hc,bd⟩ := B.sign_control h hn
  refine ⟨max C (Real.sqrt (C+1)),le_max_of_le_left hc,fun t ht => ?_⟩
  let g := fun (j : Fin n × Bool) z => portion j.2 (B.sample t (F.X j.1) z)
  have mg (j) : Measurable (g j) := by
    have m := B.sample_meas t (Lp.stronglyMeasurable (F.X j.1)).measurable
    unfold g portion
    split <;> fun_prop
  choose u pos norm eq using fun j => B.lift_sample (mg j)
    (fun _ => portion_nonneg _ _) hc (fun T hT => (bd t ht j.1 j.2 T hT).2)
  refine ⟨u,⟨pos,fun j => (norm j).trans (le_max_right _ _),?_⟩,fun i b => eq (i,b)⟩
  intro j T hT
  change (∫ z in {z : S × ℝ | z.2 < T}, u j z ∂B.reference.law) ≤ _
  rw [B.lift_set_integral (eq j) (measurableSet_lt measurable_snd measurable_const),
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => portion_nonneg _ _)
      (mg j).aestronglyMeasurable]
  have e := ENNReal.toReal_mono ENNReal.ofReal_ne_top (bd t ht j.1 j.2 T hT).1
  rw [ENNReal.toReal_ofReal (mul_nonneg hc hT)] at e
  exact e.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hT)

variable {B} {X : Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ} {u : B.reference.Samples}

theorem Represents.exitMoment (h : B.Represents X t u) (i : Fin n) (v : V) :
    B.reference.exitMoment u i v = B.windowMass v t (X i) := by
  let φ := (B.band v).indicator fun _ => (1 : ℝ)
  have f : B.reference.law (B.band v) ≠ ∞ := B.reference.finite_window v
  have lp : MemLp φ 2 B.reference.law :=
    memLp_indicator_const 2 (B.band_meas v).nullMeasurableSet (1:ℝ) (Or.inr f)
  have e (μ : Measure (S × ℝ)) (g : S × ℝ → ℝ) :
      (∫ z, φ z * g z ∂μ) = ∫ z in B.band v, g z ∂μ := by
    rw [← integral_indicator (B.band_meas v)]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ B.band v <;> simp [φ,hz]
  have l := B.lift_pairing (u := fun b => u (i,b)) (f := B.sample t (X i)) (h i) lp
  rw [e,e,e] at l
  exact l

/-- Smooth test of the actual field at scale t, integrated over rays.
Its definition is independent of the extraction and the reference law. -/
def smoothSample (B : BoundaryFrame hK) (X : Fin n → V → ℝ)
    (t : ℝ) (b : Cutoff) (ψ : C(V,ℝ)) :=
  ∑ i, ∫ z, layerTest b ψ i (B.projection z) * B.sample t (X i) z ∂B.depths

theorem Represents.smoothMoment (h : B.Represents X t u)
    (b : Cutoff) (hb : b.rOut < 1 / 2) (ψ : C(V,ℝ)) :
    B.reference.smoothMoment u b ψ = B.smoothSample X t b ψ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact B.lift_pairing (u := fun s => u (i,s)) (f := B.sample t (X i)) (h i)
    (B.reference.tests i b hb ψ)

end BoundaryFrame

end Matheron.Surface
