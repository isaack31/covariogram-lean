import ChartMass
import SharpStrip
import SpanComparison

/-! The projected surface mass of an interval is its open strip
length. Directions are never identified with their negatives. -/
open Set MeasureTheory Filter Metric Matheron.Surface
open scoped ENNReal Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Axes" => OrthonormalBasis (Fin 2) ℝ X
variable {D : Set X} {p n : X}

def slopeDir (b : Axes) (s : ℝ) : X := b 0 + s • b 1

def reversed (b : Axes) : Axes := b.map (LinearIsometryEquiv.neg ℝ)

@[simp] theorem reversed_apply (b : Axes) (i : Fin 2) : reversed b i = -b i := rfl

theorem reversed_slope (b : Axes) (s : ℝ) : slopeDir (reversed b) s = -slopeDir b s := by
  simp [slopeDir,add_comm]

theorem reversed_mass (μ : Measure X) (b : Axes) :
    chartMass μ (reversed b) = rearMass μ b := by
  ext T m
  have me (B : Axes) : MeasurableSet ((tilt B ⁻¹' T) ∩ sectorBand B) :=
    (m.preimage (tilt_measurable B)).inter
      (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet
  rw [rearMass,chartMass,chartMass,Measure.map_apply (tilt_measurable _) m,
    Measure.map_apply (tilt_measurable _) m,Measure.restrict_apply (m.preimage (tilt_measurable _)),
    Measure.restrict_apply (m.preimage (tilt_measurable _)),
    Measure.map_apply continuous_neg.measurable (me b)]
  congr 1
  ext x
  simp only [mem_inter_iff,mem_preimage,sectorBand,mem_ofPred_eq,tilt,reversed_apply,
    inner_neg_left,inner_neg_right]

def slopeFrame (b : Axes) (p : X) : ArcChart :=
  ⟨b.reindex (Equiv.swap 0 1),p,0⟩

@[simp] theorem slope_x (b : Axes) (p y : X) :
    (slopeFrame b p).abscissa y = ⟪b 1,y-p⟫ := by
  simp [slopeFrame,ArcChart.abscissa]

@[simp] theorem slope_depth (b : Axes) (p y : X) :
    (slopeFrame b p).depth y = ⟪b 0,p-y⟫ := by
  simp [slopeFrame,ArcChart.depth]

theorem slope_value (b : Axes) (p y : X) (s : ℝ) :
    s * (slopeFrame b p).abscissa y - (slopeFrame b p).depth y =
    ⟪slopeDir b s,y-p⟫ := by
  rw [slope_x,slope_depth,slopeDir,inner_add_left,real_inner_smul_left]
  simp only [inner_sub_right]
  ring

private theorem tilted_open (b : Axes) (s t : ℝ) :
    IsOpen ((tilt b ⁻¹' Ioo s t) ∩ sectorBand b) := by
  have e : (tilt b ⁻¹' Ioo s t) ∩ sectorBand b =
      ({x | s * ⟪b 0,x⟫ < ⟪b 1,x⟫} ∩ {x | ⟪b 1,x⟫ < t * ⟪b 0,x⟫}) ∩ sectorBand b := by
    ext x
    by_cases h : 0 < ⟪b 0,x⟫
    · simp [sectorBand,h,tilt,lt_div_iff₀ h,div_lt_iff₀ h]
    · simp [sectorBand,h]
  rw [e]
  exact ((isOpen_lt (by fun_prop) (by fun_prop)).inter
    (isOpen_lt (by fun_prop) (by fun_prop))).inter (isOpen_lt continuous_const (by fun_prop))

theorem chart_strip (hd : Body D) (b : Axes) (p : X) (s t : ℝ) :
    chartMass (surface (body hd)) b (Ioo s t) = μH[1] ((slopeFrame b p).strip D s t) := by
  rw [chartMass,Measure.map_apply (tilt_measurable _) measurableSet_Ioo,
    Measure.restrict_apply (measurableSet_Ioo.preimage (tilt_measurable _)),
    surface_length hd (tilted_open b s t)]
  congr 1
  ext y
  constructor
  · rintro ⟨hy,v,⟨hv,pos⟩,_,sup⟩
    change 0 < ⟪b 0,v⟫ at pos
    refine ⟨hy,tilt b v,hv,fun z hz => ?_⟩
    rw [slope_value,slope_value]
    apply le_of_mul_le_mul_left _ pos
    rw [← real_inner_smul_left,← real_inner_smul_left,slopeDir,tilt_axis b v pos,
      inner_sub_right,inner_sub_right]
    exact sub_le_sub (sup _ hz) le_rfl
  · rintro ⟨hy,u,hu,sup⟩
    let w := slopeDir b u
    have h₀ : ⟪b 0,w⟫ = 1 := by
      simp [w,slopeDir,inner_add_right,real_inner_smul_right,b.inner_eq_ite]
    have h₁ : ⟪b 1,w⟫ = u := by
      simp [w,slopeDir,inner_add_right,real_inner_smul_right,b.inner_eq_ite]
    have nz : 0 < ‖w‖ := norm_pos_iff.mpr (by rintro h; simp [h] at h₀)
    let v := ‖w‖⁻¹ • w
    have pos : 0 < ⟪b 0,v⟫ := by
      unfold v
      rw [real_inner_smul_right,h₀,mul_one]
      exact inv_pos.mpr nz
    have slope : tilt b v = u := by
      simp only [tilt,v,real_inner_smul_right,h₀,h₁,mul_one]
      rw [mul_div_cancel_left₀ _ (inv_pos.mpr nz).ne']
    refine ⟨hy,v,⟨show tilt b v ∈ Ioo s t from slope.symm ▸ hu,pos⟩,?_,fun z hz => ?_⟩
    · exact norm_smul _ _ |>.trans (by rw [Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ nz.ne'])
    · have h := sup _ hz
      rw [slope_value,slope_value,inner_sub_right,inner_sub_right,sub_le_sub_iff_right] at h
      simp only [v,real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr nz.le)

end Matheron.Contact.Facet
