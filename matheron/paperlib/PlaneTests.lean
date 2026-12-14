import PlaneDepth
import DepthSamples

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal Pointwise
noncomputable section
namespace Matheron.LaplaceTests

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

/-- Dominated convergence with a varying multiplier. The test error
vanishes almost everywhere. Only a weighted second moment is required
of the multiplier, which may have no pointwise limit. -/
theorem changing_test {f Y : ℕ → α → ℝ} {H : α → ℝ}
    (mf : ∀ j, Measurable (f j)) (my : ∀ j, Measurable (Y j)) (ih : Integrable H μ)
    (dom : ∀ j, ∀ᵐ z ∂μ, |f j z| ≤ H z)
    (lim : ∀ᵐ z ∂μ, Tendsto (fun j => f j z) atTop (𝓝 0))
    {L : ℝ} (pl : 0 ≤ L)
    (en : ∀ j, Integrable (fun z => H z * Y j z ^ 2) μ ∧ (∫ z, H z * Y j z ^ 2 ∂μ) ≤ L) :
    (∀ j, Integrable (fun z => f j z * Y j z) μ) ∧
      Tendsto (fun j => ∫ z, f j z * Y j z ∂μ) atTop (𝓝 0) := by
  have int (j) : Integrable (fun z => |f j z|) μ :=
    ih.mono' (continuous_abs.measurable.comp (mf j)).aestronglyMeasurable ((dom j).mono fun _ h => by
      rwa [Real.norm_eq_abs,abs_abs])
  have b (j) (a : ℝ) (pa : 0 < a) : ∀ᵐ z ∂μ,
      ‖f j z * Y j z‖ ≤ a⁻¹ * |f j z| + a * (H z * Y j z ^ 2) := by
    filter_upwards [dom j] with z hz
    have e : |Y j z| ≤ a⁻¹ + a * Y j z ^ 2 := by
      apply le_of_mul_le_mul_left _ pa
      rw [mul_add,mul_inv_cancel₀ pa.ne']
      nlinarith only [sq_nonneg (1-a*|Y j z|),sq_abs (Y j z),sq_nonneg (a*Y j z),
        zero_le_one (α := ℝ),congrArg (fun x => a^2*x) (sq_abs (Y j z))]
    rw [Real.norm_eq_abs,abs_mul]
    linarith only [mul_le_mul_of_nonneg_left e (abs_nonneg (f j z)),
      mul_le_mul_of_nonneg_right hz (mul_nonneg pa.le (sq_nonneg (Y j z)))]
  refine ⟨fun j => (((int j).const_mul _).add ((en j).1.const_mul _)).mono'
    ((mf j).mul (my j)).aestronglyMeasurable (b j 1 zero_lt_one),?_⟩
  have t : Tendsto (fun j => ∫ z, |f j z| ∂μ) atTop (𝓝 0) := by
    have l := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun j z => |f j z|) (f := fun _ => 0) H
      (fun j => (continuous_abs.measurable.comp (mf j)).aestronglyMeasurable) ih
      (fun j => (dom j).mono fun _ h => by rwa [Real.norm_eq_abs,abs_abs])
      (lim.mono fun _ h => by simpa using h.abs)
    simpa using l
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let a := ε/2/(L+1)
  have pa : 0 < a := by unfold a;positivity
  have p : a*L < ε/2 := by
    have e : a*(L+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
    linarith
  have l := t.const_mul a⁻¹
  rw [mul_zero] at l
  filter_upwards [l.eventually (gt_mem_nhds (half_pos he))] with j hj
  rw [dist_zero_right]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le
    (((int j).const_mul _).add ((en j).1.const_mul _)) (b j a pa)) ?_
  simp only [Pi.add_apply]
  rw [integral_add ((int j).const_mul _) ((en j).1.const_mul _),integral_const_mul,integral_const_mul]
  have k := mul_le_mul_of_nonneg_left (en j).2 pa.le
  change a⁻¹ * (∫ z, |f j z| ∂μ) < ε/2 at hj
  linarith only [p,k,hj]

end Matheron.LaplaceTests

namespace Matheron.Surface
open Tails
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
local notation "P" => V × ℝ
variable {K : Set (EuclideanSpace ℝ (Fin n))}

variable {hK : Body K}
namespace BoundaryFrame
variable (B : BoundaryFrame hK)

open Caps PhysicalField

def scaledKernel (b : Cutoff) (γ : ℝ) (z : S × ℝ) := depthKernel b (γ*z.2)

theorem scaled_integrable (b : Cutoff) {γ : ℝ} (pγ : 0 < γ) :
    Integrable (scaledKernel (n := n) b γ) B.depths := by
  have i : IntegrableOn (fun s => depthKernel b (γ*s)) (Ioi (0:ℝ)) volume :=
    (integrableOn_Ioi_comp_mul_left_iff _ _ pγ).mpr (by
      rw [mul_zero];exact (depth_regular b).2.2.2)
  exact i.comp_snd B.law

private theorem weighted_square (b : Cutoff) {γ : ℝ} (pγ : 0 < γ)
    {C : ℝ} (hc : 0 ≤ C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ g : S × ℝ → ℝ, Measurable g →
      (∀ T, 0 ≤ T → (∫⁻ z in {z : S × ℝ | z.2 < T},
        ENNReal.ofReal (g z ^ 2) ∂B.depths) ≤ ENNReal.ofReal (C*T)) →
        Integrable (fun z => scaledKernel b γ z * g z ^ 2) B.depths ∧
        (∫ z, scaledKernel b γ z * g z ^ 2 ∂B.depths) ≤ L := by
  let k := fun s => depthKernel b (γ*s)
  obtain ⟨cb,pb,db,ib⟩ := depth_regular b
  have ck : Continuous k := cb.comp (continuous_const.mul continuous_id)
  have ik : IntegrableOn k (Ioi (0:ℝ)) volume :=
    (integrableOn_Ioi_comp_mul_left_iff _ _ pγ).mpr (by rw [mul_zero];exact ib)
  let L := (C+1) * (∫ s in Ioi (0:ℝ), k s)
  have lp : 0 ≤ L := mul_nonneg (by positivity) (integral_nonneg (fun _ => pb _))
  refine ⟨L,lp,fun g mg bound => ?_⟩
  let d := fun z => ENNReal.ofReal (g z ^ 2)
  have md : Measurable d := (mg.pow_const 2).ennreal_ofReal
  have a : ∀ᵐ z ∂B.depths, 0 < z.2 := Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem measurableSet_Ioi)
  have ac : ∀ᵐ z ∂B.depths.withDensity d, 0 < z.2 :=
    a.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have cap (T : ℝ) (ht : 0 ≤ T) : B.depths.withDensity d {z | z.2 < T} ≤
      ENNReal.ofReal C * ENNReal.ofReal T := by
    rw [withDensity_apply _ (measurableSet_lt measurable_snd measurable_const),
      ← ENNReal.ofReal_mul hc]
    exact bound T ht
  have h := kernel_bound ac ENNReal.ofReal_lt_top cap ck (fun s => pb _)
    (fun _ _ l => db (mul_le_mul_of_nonneg_left l pγ.le))
  rw [← ofReal_integral_eq_lintegral_ofReal ik (.of_forall fun _ => pb _),
    lintegral_withDensity_eq_lintegral_mul _ md (g := fun z => ENNReal.ofReal (k z.2))
      (ck.measurable.comp measurable_snd).ennreal_ofReal] at h
  let f := fun z : S × ℝ => scaledKernel b γ z * g z ^ 2
  have nn : 0 ≤ᵐ[B.depths] f := .of_forall fun _ => mul_nonneg (pb _) (sq_nonneg _)
  have le : (∫⁻ z, ENNReal.ofReal (f z) ∂B.depths) ≤ ENNReal.ofReal L := by
    unfold L
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add hc zero_le_one,ENNReal.ofReal_one]
    refine le_trans (le_of_eq ?_) h
    apply lintegral_congr
    intro z
    change ENNReal.ofReal (k z.2 * (g z)^2) = ENNReal.ofReal (g z ^ 2) * ENNReal.ofReal (k z.2)
    rw [mul_comm, ENNReal.ofReal_mul (sq_nonneg _)]
  have m : Measurable f := (ck.measurable.comp measurable_snd).mul (mg.pow_const 2)
  have i : Integrable f B.depths := ⟨m.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal nn).mpr
    (lt_of_le_of_lt le ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i nn, ENNReal.ofReal_le_ofReal_iff lp] at le
  exact ⟨i,le⟩

variable {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {D : C(EuclideanSpace ℝ (Fin n),EuclideanSpace ℝ (Fin n))}
    {F : PhysicalField K p D}

theorem sample_cost (hn : 1 ≤ n) (h : F.LayerControl hK) (b : Cutoff)
    {γ : ℝ} (pγ : 0 < γ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, 0 < t → ∀ i,
      Integrable (fun z => scaledKernel b γ z * B.sample t (F.X i) z ^ 2) B.depths ∧
      (∫ z, scaledKernel b γ z * B.sample t (F.X i) z ^ 2 ∂B.depths) ≤ L := by
  obtain ⟨_,C,_,hc,s⟩ := h
  obtain ⟨L,pl,bound⟩ := B.weighted_square b pγ hc
  refine ⟨L,pl,fun t ht i => bound _ (B.sample_meas t
    (Lp.stronglyMeasurable (F.X i)).measurable) (fun T hT => ?_)⟩
  rcases hT.eq_or_lt with rfl|pt
  · rw [B.depth_restrict];simp
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.compact.measure_lt_top.ne
  let f := fun x => 1 + ∑ j, F.X j x ^ 2
  have int : IntegrableOn f K volume := (integrable_const (1:ℝ)).add
    (integrable_finsetSum _ (fun j _ => (Lp.memLp (F.X j)).integrable_sq))
  have mf : Measurable f := by
    have ms (i) := (Lp.stronglyMeasurable (F.X i)).measurable
    unfold f;fun_prop
  refine B.slab_bound hn ht mf (fun x => by unfold f;positivity) int (s _ (mul_pos ht pt)).2 ?_
  have a : ∀ᵐ z ∂B.depths, 0 < z.2 := Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [a] with z hz
  rw [sample,mul_pow]
  have ie : B.weight t z ^ 2 ≤ B.weight t z := by
    rw [sq];exact mul_le_of_le_one_right (B.weight_nonneg _ _) (B.weight_le_one ht hz)
  exact mul_le_mul ie ((Finset.single_le_sum (f := fun j => F.X j (B.depthPoint t z) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
    (sq_nonneg _) (B.weight_nonneg _ _)

def Admissible (γ : ℝ) (M : S × ℝ → P) : Prop :=
  Measurable M ∧ ∀ᵐ z ∂B.depths, ‖(M z).1‖ = 1 ∧ γ*z.2 ≤ (M z).2

theorem admissible {γ : ℝ} (le : γ ≤ 1) : B.Admissible γ B.projection := by
  refine ⟨B.projection_meas,?_⟩
  have a : ∀ᵐ z ∂B.depths, 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  exact a.mono fun z hz => ⟨B.dir_unit _,mul_le_of_le_one_left hz.le le⟩

theorem layer_cont (b : Cutoff) (ψ : C(V,ℝ)) (i : Fin n) : Continuous (layerTest b ψ i) := by
  have c := (depth_regular b).1
  unfold layerTest
  fun_prop

theorem layer_bound {γ : ℝ} {M : S × ℝ → P} (h : B.Admissible γ M) (b : Cutoff)
    {ψ : C(V,ℝ)} {R : ℝ} (bd : ∀ v ∈ sphere (0:V) 1, ‖ψ v‖ ≤ R) (i : Fin n) :
    ∀ᵐ z ∂B.depths, |layerTest b ψ i (M z)| ≤ R * scaledKernel b γ z := by
  filter_upwards [h.2] with z hz
  have p := bd _ (mem_sphere_zero_iff_norm.mpr hz.1)
  have l := PiLp.norm_apply_le (M z).1 i
  rw [hz.1,Real.norm_eq_abs] at l
  obtain ⟨_,k,d,_⟩ := depth_regular b
  rw [layerTest,abs_mul,abs_mul,abs_of_nonneg (k _),mul_comm R]
  exact (mul_le_of_le_one_right (mul_nonneg (k _) (abs_nonneg _)) l).trans
    (mul_le_mul (d hz.2) p (abs_nonneg _) (k _))

theorem layer_int (hn : 1 ≤ n) (h : F.LayerControl hK) (b : Cutoff) (ψ : C(V,ℝ)) (i : Fin n)
    {γ : ℝ} (pγ : 0 < γ) {t : ℝ} (ht : 0 < t)
    {M : S × ℝ → P} (m : B.Admissible γ M) :
    Integrable (fun z => layerTest b ψ i (M z) * B.sample t (F.X i) z) B.depths := by
  obtain ⟨R,bd⟩ := (isCompact_sphere (0:V) 1).exists_bound_of_continuousOn ψ.continuous.continuousOn
  obtain ⟨L,_,en⟩ := B.sample_cost hn h b pγ
  have mv := B.sample_meas t (Lp.stronglyMeasurable (F.X i)).measurable
  have mi := (B.scaled_integrable b pγ).add (en t ht i).1
  refine (mi.const_mul |R|).mono'
    ((((layer_cont b ψ i).measurable.comp m.1).mul mv).aestronglyMeasurable) ?_
  filter_upwards [B.layer_bound m b bd i] with z hz
  rw [Real.norm_eq_abs,abs_mul,Pi.add_apply,← mul_one_add]
  have k : 0 ≤ scaledKernel b γ z := (depth_regular b).2.1 _
  refine (mul_le_mul (hz.trans (mul_le_mul_of_nonneg_right (le_abs_self R) k))
    (show |B.sample t (F.X i) z| ≤ 1+B.sample t (F.X i) z ^ 2 by
      nlinarith [sq_abs (B.sample t (F.X i) z),sq_nonneg (|B.sample t (F.X i) z|-1)])
    (abs_nonneg _) (by positivity)).trans_eq (mul_assoc _ _ _)

theorem layer_limit (hn : 1 ≤ n) (h : F.LayerControl hK) (b : Cutoff) (ψ : C(V,ℝ))
    {γ : ℝ} (pγ : 0 < γ) (le : γ ≤ 1) {t : ℕ → ℝ} (pt : ∀ j, 0 < t j)
    {M : ℕ → S × ℝ → P} (m : ∀ j, B.Admissible γ (M j))
    (lim : ∀ᵐ z ∂B.depths, Tendsto (fun j => M j z) atTop (𝓝 (B.projection z))) (i : Fin n) :
    Tendsto (fun j =>
      (∫ z, layerTest b ψ i (M j z) * B.sample (t j)⁻¹ (F.X i) z ∂B.depths) -
      ∫ z, layerTest b ψ i (B.projection z) * B.sample (t j)⁻¹ (F.X i) z ∂B.depths)
      atTop (𝓝 0) := by
  obtain ⟨R,bd⟩ := (isCompact_sphere (0:V) 1).exists_bound_of_continuousOn ψ.continuous.continuousOn
  obtain ⟨L,pl,en⟩ := B.sample_cost hn h b pγ
  let f := fun j z => layerTest b ψ i (M j z) - layerTest b ψ i (B.projection z)
  let Y := fun j => B.sample (t j)⁻¹ (F.X i)
  let H := fun z : S × ℝ => (2*|R|)*scaledKernel b γ z
  have mf (j) : Measurable (f j) := ((layer_cont b ψ i).measurable.comp (m j).1).sub
    ((layer_cont b ψ i).measurable.comp B.projection_meas)
  have my (j) : Measurable (Y j) := B.sample_meas _ (Lp.stronglyMeasurable (F.X i)).measurable
  have hi : Integrable H B.depths := (B.scaled_integrable b pγ).const_mul _
  have dom (j) : ∀ᵐ z ∂B.depths, |f j z| ≤ H z := by
    filter_upwards [B.layer_bound (m j) b bd i,B.layer_bound (B.admissible le) b bd i] with z a d
    unfold f H
    exact (abs_sub _ _).trans ((add_le_add a d).trans (by
      rw [← add_mul,← two_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
        ((depth_regular b).2.1 _)))
  have conv : ∀ᵐ z ∂B.depths, Tendsto (fun j => f j z) atTop (𝓝 0) := by
    filter_upwards [lim] with z hz
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
      simp only [sub_zero];exact (tendsto_iff_norm_sub_tendsto_zero.mp
        ((layer_cont b ψ i).continuousAt.tendsto.comp hz)))
  have l (j) : Integrable (fun z => H z * Y j z ^ 2) B.depths ∧
      (∫ z, H z * Y j z ^ 2 ∂B.depths) ≤ 2 * |R| * L := by
    obtain ⟨a,d⟩ := en _ (inv_pos.mpr (pt j)) i
    unfold H
    simp_rw [mul_assoc (2*|R|)]
    refine ⟨a.const_mul _,?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left d (by positivity)
  have r := (LaplaceTests.changing_test mf my hi dom conv (by positivity) l).2
  refine r.congr (fun j => ?_)
  rw [← integral_sub (B.layer_int hn h b ψ i pγ (inv_pos.mpr (pt j)) (m j))
    (B.layer_int hn h b ψ i pγ (inv_pos.mpr (pt j)) (B.admissible le))]
  simp only [f,Y,sub_mul]

end BoundaryFrame

end Matheron.Surface
