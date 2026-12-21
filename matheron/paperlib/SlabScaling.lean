import FixedDamping
import FibreTilts

/-! Scale just the normal and the tangential coordinate. The
Jacobian in the other four coordinates is fixed throughout. -/
open Set MeasureTheory MeasureTheory.Measure Filter Matheron.Boundary
open scoped NNReal Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
open Tangential
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

namespace ChordFrame
variable {n : X} (F : ChordFrame n) (e : Frame) {s l : ℝ}

private def stretch (s l : ℝ) (p : X × Y) : Chart :=
  (-s * (F.coord p.1).2,packFive (l⁻¹ * (F.coord p.1).1,p.2))

private theorem scalar_map {t : ℝ} (nt : t ≠ 0) :
    MeasurePreserving (fun x : ℝ => t*x) volume
      (NNReal.mk |t⁻¹| (abs_nonneg _) • volume) := by
  refine ⟨measurable_const.mul measurable_id,?_⟩
  have eq := Measure.map_addHaar_smul (volume : Measure ℝ) nt
  rw [Module.finrank_self,pow_one,ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)] at eq
  exact eq

private theorem stretch_map (ps : 0 < s) (pl : 0 < l) :
    MeasurePreserving (F.stretch s l) volume
      (NNReal.mk (s⁻¹*l) (by positivity) • volume) := by
  have xy := (scalar_map (neg_ne_zero.mpr ps.ne')).prod
    (scalar_map (inv_ne_zero pl.ne'))
  rw [Measure.prod_smul_right,Measure.prod_smul_left,smul_smul] at xy
  have norm : NNReal.mk |(l⁻¹)⁻¹| (abs_nonneg _) * NNReal.mk |(-s)⁻¹| (abs_nonneg _) =
      NNReal.mk (s⁻¹*l) (by positivity) := by
    ext
    simp [abs_of_pos pl,abs_of_pos ps,mul_comm]
  rw [norm] at xy
  have rot : MeasurePreserving (fun x : X => ((F.coord x).2,(F.coord x).1)) :=
    Measure.measurePreserving_swap.comp F.mp
  have sc := (xy.comp rot).prod (MeasurePreserving.id (volume : Measure Y))
  rw [Measure.prod_smul_left] at sc
  let T (p : (ℝ × ℝ) × Y) : Chart := (p.1.1,packFive (p.1.2,p.2))
  have mp : MeasurePreserving T :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod packFive_preserving).comp
      (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure Y))
  let c := NNReal.mk (s⁻¹*l) (by positivity)
  have mp' : MeasurePreserving T (c • volume) (c • volume) :=
    ⟨mp.measurable,by rw [Measure.map_smul,mp.map_eq];exact mp.measurable.aemeasurable⟩
  exact mp'.comp sc

private def stretchMap (s l : ℝ) : (X × Y) →ₗ[ℝ] Chart where
  toFun := F.stretch s l
  map_add' x y := by
    apply Prod.ext
    · simp [stretch,F.eq,inner_add_right,mul_add]
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [stretch,F.eq,inner_add_right,mul_add]
    simp [stretch]
  map_smul' t x := by
    apply Prod.ext
    · simp [stretch,F.eq,real_inner_smul_right,mul_left_comm]
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [stretch,F.eq,real_inner_smul_right,mul_left_comm]
    simp [stretch]

private theorem stretch_bijective (ps : 0 < s) (pl : 0 < l) :
    Function.Bijective (F.stretchMap s l) := by
  have dim : Module.finrank ℝ (X × Y) = Module.finrank ℝ Chart := by
    simp [Chart,Five,Module.finrank_prod]
  suffices sur : Function.Surjective (F.stretchMap s l) from
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr sur,sur⟩
  rintro ⟨x,y⟩
  let w : Y := WithLp.toLp 2 (fun j : Fin 4 => y j.succ)
  refine ⟨(F.coord.symm (l*y 0,(-s)⁻¹*x),w),?_⟩
  change F.stretch s l _ = _
  rw [stretch,F.coord.apply_symm_apply,mul_inv_cancel_left₀ (neg_ne_zero.mpr ps.ne'),
    inv_mul_cancel_left₀ pl.ne']
  congr 1
  ext i
  exact Fin.cases (packFive_zero _) (fun j => packFive_succ _ j) i

def linear (ps : 0 < s) (pl : 0 < l) : E ≃L[ℝ] Chart :=
  e.trans (LinearEquiv.ofBijective (F.stretchMap s l)
    (F.stretch_bijective ps pl)).toContinuousLinearEquiv

theorem linear_apply (ps : 0 < s) (pl : 0 < l) (x : E) :
    F.linear e ps pl x = (-s * ⟪n,(e x).1⟫,packFive (l⁻¹ * ⟪F.basis 0,(e x).1⟫,(e x).2)) := by
  change F.stretch s l (e x) = _
  rw [stretch,F.eq]

local instance : (volume : Measure (X × Y)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

def jac (e : Frame) : ℝ≥0 :=
  let _ : (Measure.map e volume).IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  (Measure.map e volume).addHaarScalarFactor (volume : Measure (X × Y))

theorem jac_pos (e : Frame) : 0 < (jac e : ℝ) := by
  let _ : (Measure.map e volume).IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  exact addHaarScalarFactor_pos_of_isAddHaarMeasure (Measure.map e volume) volume

theorem linear_map (ps : 0 < s) (pl : 0 < l) :
    Measure.map (F.linear e ps pl) volume =
      (jac e * NNReal.mk (s⁻¹*l) (by positivity)) • volume := by
  let _ : (Measure.map e volume).IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  have base : Measure.map e volume = jac e • volume :=
    isAddLeftInvariant_eq_smul (Measure.map e volume) volume
  have sc := F.stretch_map ps pl
  change Measure.map (F.stretch s l ∘ e) volume = _
  rw [← Measure.map_map sc.measurable e.continuous.measurable,base,
    Measure.map_smul _ sc.measurable.aemeasurable,sc.map_eq,smul_smul]

end ChordFrame
end Matheron.Contact
