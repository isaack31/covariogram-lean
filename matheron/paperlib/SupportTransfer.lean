import SupportSize
import CentredVariation

/-! Move the area and the oscillating integral by the same affine
chart. Choose a point of the increment above its horizontal midpoint. -/
open Set MeasureTheory MeasureTheory.Measure Metric Matheron.Boundary
open scoped NNReal Pointwise Topology
noncomputable section
namespace Matheron.Profile
local notation "P" => ℝ × ℝ
local instance : (volume : Measure P).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {C : Set P} {T : Set W}

private theorem area_scale (e : W ≃L[ℝ] P) (v : W) :
    ∃ d > (0:ℝ), ∀ A : Set W, IsCompact A →
      let f := fun z => e (z+v)
      volume.real A = d * volume.real (f '' A) ∧
      ∀ g : P → ℝ, Continuous g →
        (∫ z in A, g (f z)) = d * ∫ z in f '' A, g z := by
  let f := fun z => e (z+v)
  have cf : Continuous f := by unfold f; fun_prop
  have inj : Function.Injective f := fun _ _ h => add_right_cancel (e.injective h)
  let μ := (volume : Measure W).map e
  have map : (volume : Measure W).map f = μ := by
    rw [show f = e ∘ (fun z => z+v) from rfl,← Measure.map_map e.continuous.measurable
      (measurePreserving_add_right volume v).measurable,(measurePreserving_add_right volume v).map_eq]
  let : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  let a := μ.addHaarScalarFactor volume
  have hp : (0 : ℝ≥0) < a := addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  rw [show μ = a • (volume : Measure P) from isAddLeftInvariant_eq_smul μ volume] at map
  refine ⟨a,hp,fun A k => ?_⟩
  have ms := (k.image cf).measurableSet
  constructor
  · have eq : ((volume : Measure W).map f).real (f '' A) = volume.real A := by
      rw [measureReal_def,Measure.map_apply cf.measurable ms,preimage_image_eq _ inj]
      rfl
    rw [map,measureReal_nnreal_smul_apply] at eq
    exact eq.symm
  intro g cg
  have h := setIntegral_map (μ := volume) (g := f) ms cg.aestronglyMeasurable cf.aemeasurable
  rw [preimage_image_eq _ inj,map,Measure.restrict_smul,integral_smul_nnreal_measure,
    NNReal.smul_def,smul_eq_mul] at h
  exact h.symm

omit [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] in
private theorem pick_centre (e : W ≃L[ℝ] P) (U : Set W) (ku : IsCompact U) (vu : Convex ℝ U)
    (nu : U.Nonempty) : ∃ b ∈ U, ∃ δ, Width (e '' ((-b) +ᵥ U)) δ := by
  let f := fun z => (e z).1
  have cf : Continuous f := continuous_fst.comp e.continuous
  obtain ⟨x,hx,lo⟩ := ku.exists_isMinOn nu cf.continuousOn
  obtain ⟨y,hy,hi⟩ := ku.exists_isMaxOn nu cf.continuousOn
  let b := midpoint ℝ x y
  have hb : b ∈ U := vu.midpoint_mem hx hy
  let δ := (f y-f x)/2
  have mid : f b = (f x + f y)/2 := by
    unfold f b
    rw [midpoint_eq_smul_add,map_smul,map_add,invOf_eq_inv]
    change (2:ℝ)⁻¹ * ((e x).1 + (e y).1) = _
    ring
  have key (z : W) : (e (-b +ᵥ z)).1 = f z - (f x + f y)/2 := by
    rw [← mid,vadd_eq_add,map_add,map_neg,Prod.fst_add,Prod.fst_neg,neg_add_eq_sub]
  have cv := (vu.translate (-b)).linear_image e.toLinearMap
  refine ⟨b,hb,δ,((ku.vadd _).image e.continuous),cv,div_nonneg (sub_nonneg.mpr (lo hy)) (by norm_num),?_⟩
  apply Subset.antisymm
  · rintro _ ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
    rw [key]
    have l : f x ≤ f z := lo hz
    have h : f z ≤ f y := hi hz
    unfold δ
    constructor <;> linarith
  have interval : Convex ℝ (Prod.fst '' (e '' ((-b) +ᵥ U))) :=
    cv.linear_image (LinearMap.fst ℝ ℝ ℝ)
  apply interval.ordConnected.out
  · exact ⟨_,⟨_,vadd_mem_vadd_set hx,rfl⟩,by rw [key]; unfold δ; ring⟩
  exact ⟨_,⟨_,vadd_mem_vadd_set hy,rfl⟩,by rw [key]; unfold δ; ring⟩

/-- Only increments with a centred horizontal projection are needed. -/
theorem gain_of_profile (e : W ≃L[ℝ] P) (v : W) (kt : IsCompact T)
    (chart : (fun z => e (z+v)) '' T = C) (k : Width C 1) (o : (0:P) ∈ interior C)
    (g : P → ℝ) (cg : UniformContinuous g)
    (zero : ∀ s : W, (∫ z in T, g (e (z+s+v))) = 0)
    {c η : ℝ} (pc : 0 < c) (pe : 0 < η)
    (low : ∀ (U : Set P) {δ : ℝ}, Width U δ → δ < η →
      c * (δ + height U) ≤ ∫ z in C+U, g z) :
    VariationGain T (fun z => g (e (z+v))) := by
  obtain ⟨B,pB,ε,pε,bound⟩ := k.excess o
  obtain ⟨d,pd,transport⟩ := area_scale e v
  obtain ⟨r,pr,small⟩ := Metric.continuousAt_iff.mp (e.continuous.continuousAt (x := 0))
    _ (lt_min pε pe)
  have uc : UniformContinuous (fun z => g (e (z+v))) :=
    cg.comp (e.toContinuousLinearMap.uniformContinuous.comp (uniformContinuous_id.add uniformContinuous_const))
  refine VariationGain.of_recenter («P» := fun V => ∃ δ, Width (e '' V) δ)
    (pick_centre e) kt uc zero (div_pos pc pB) pr ?_
  rintro V kv _ nv ⟨δ,wid⟩ tiny
  have ne : (0:P) ∈ e '' V := ⟨0,nv,map_zero e⟩
  have sizes : ∀ z ∈ e '' V, ‖z‖ < min ε η := by
    rintro _ ⟨z,hz,rfl⟩
    simpa [mem_ball] using small (show dist z 0 < r by simpa using tiny z hz)
  have upper := bound _ wid ne (fun z hz => (lt_min_iff.mp (sizes z hz)).1)
  have lower := low _ wid ((wid.small sizes).1.trans_le (min_le_right _ _))
  have ok : (fun z => e (z+v)) '' (V+T) = C + e '' V := by
    rw [← chart,add_comm V T]
    ext x
    constructor
    · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
      exact ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,by simp only [map_add]; abel⟩
    rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,b,hb,rfl⟩,by simp only [map_add]; abel⟩
  have vol := (transport _ kt).1
  have vol' := (transport _ (kv.add kt)).1
  have lap := (transport _ (kv.add kt)).2 g cg.continuous
  dsimp only at vol vol' lap
  rw [vol,vol',lap,ok,chart,← mul_sub,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ pd.le
  refine le_trans ?_ lower
  rw [div_mul_eq_mul_div,div_le_iff₀ pB,mul_assoc,mul_comm _ B]
  exact mul_le_mul_of_nonneg_left upper pc.le

end Matheron.Profile
