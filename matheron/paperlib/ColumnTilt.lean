import FubiniChords
import VolumeLevels
import PlanarLimits

/-! Disintegration of a real tilt along the projected chords.
The integrand may be the absolute error of a fibre volume, with
no continuity assumption on that volume. -/
open Set MeasureTheory Filter Matheron.Boundary
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)

structure ChordFrame (n : X₂) where
  basis : OrthonormalBasis (Fin 2) ℝ X₂
  coord : X₂ ≃ᵐ ℝ × ℝ
  last : basis 1 = n
  mp : MeasurePreserving coord
  eq : ∀ y, coord y = (⟪basis 0,y⟫,⟪n,y⟫)

namespace ChordFrame
variable {n : X₂} (A : ChordFrame n) {D : Set X₂} {q : X₂ → ℝ} {h l : ℝ}

theorem exists_frame (unit : ‖n‖ = 1) : Nonempty (ChordFrame n) := by
  obtain ⟨e,c,he,mp,eq⟩ := planar_frame n unit
  exact ⟨⟨e,c,he,mp,eq⟩⟩

def point (D : Set X₂) (r t : ℝ) : X₂ := A.coord.symm (t,supportValue D 0 n-r)

def strip (D : Set X₂) (r : ℝ) : Set ℝ := {t | A.point D r t ∈ D}

def column (D : Set X₂) (q : X₂ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in A.strip D r, q (A.point D r t)

theorem length (hd : Body D) (r : ℝ) :
    volume.real (A.strip D r) = chordDiameter D n r := by
  simpa only [strip,point,sub_sub_cancel] using
    slice_length hd A.basis A.coord A.last A.eq (supportValue D 0 n-r)

theorem one (hd : Body D) (r : ℝ) :
    A.column D (fun _ => 1) r = chordDiameter D n r := by
  rw [column,setIntegral_const,A.length hd,smul_eq_mul,mul_one]

private theorem disintegrate (hd : Body D) (iq : IntegrableOn q D) (s : ℝ) :
    (∫ y in D, Real.exp ⟪s • n,y⟫ * q y) =
      Real.exp (s*supportValue D 0 n) *
        ∫ r in Ioi (0:ℝ), Real.exp (-(s*r)) * A.column D q r := by
  let a := supportValue D 0 n
  let F := D.indicator (fun y => Real.exp ⟪s • n,y⟫ * q y)
  let G (r : ℝ) := Real.exp (s*(a-r)) * A.column D q r
  have int : Integrable F :=
    (integrable_indicator_iff hd.compact.measurableSet).mpr
      (iq.continuousOn_mul (Real.continuous_exp.comp (innerSL ℝ (s • n)).continuous).continuousOn
        hd.compact)
  have ps := MeasurePreserving.symm A.coord A.mp
  have prod : Integrable (F ∘ A.coord.symm) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ps.integrable_comp_of_integrable int
  have slice (b : ℝ) : (∫ t, (F ∘ A.coord.symm) (t,b)) = G (a-b) := by
    have ms : MeasurableSet {t : ℝ | A.coord.symm (t,b) ∈ D} :=
      hd.compact.measurableSet.preimage
        (A.coord.symm.measurable.comp (measurable_id.prodMk measurable_const))
    have eval (t : ℝ) : (F ∘ A.coord.symm) (t,b) =
        {t : ℝ | A.coord.symm (t,b) ∈ D}.indicator
          (fun t => Real.exp (s*b) * q (A.coord.symm (t,b))) t := by
      have nval := (Prod.mk.inj ((A.eq (A.coord.symm (t,b))).symm.trans
        (A.coord.apply_symm_apply _))).2
      rw [Function.comp_apply]
      unfold F
      by_cases hy : A.coord.symm (t,b) ∈ D
      · rw [indicator_of_mem hy,indicator_of_mem (show t ∈ {_t : ℝ |
          A.coord.symm (_t,b) ∈ D} from hy),real_inner_smul_left,nval]
      rw [indicator_of_notMem hy,indicator_of_notMem
        (show t ∉ {_t : ℝ | A.coord.symm (_t,b) ∈ D} from hy)]
    simp_rw [eval]
    rw [integral_indicator ms,integral_const_mul]
    simp only [G,column,strip,point,a,sub_sub_cancel]
  have cut : (Ici (0:ℝ)).indicator G = G := by
    funext r
    by_cases hr : r ∈ Ici (0:ℝ)
    · rw [indicator_of_mem hr]
    have empty : A.strip D r = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      have h := (Prod.mk.inj ((A.eq (A.point D r t)).symm.trans
        (A.coord.apply_symm_apply (t,supportValue D 0 n-r)))).2
      have depth := (level_range hd (show A.point D r t ∈ D from ht) n).1
      rw [h,sub_sub_cancel] at depth
      exact hr depth
    rw [indicator_of_notMem hr]
    simp [G,column,empty]
  rw [← integral_indicator hd.compact.measurableSet,← ps.integral_comp' F,Measure.volume_eq_prod]
  change (∫ z, (F ∘ A.coord.symm) z ∂(volume.prod volume)) = _
  rw [integral_prod_symm (F ∘ A.coord.symm) prod]
  simp_rw [slice]
  have domain : (∫ x, G x) = ∫ x in Ioi (0:ℝ), G x := by
    rw [← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici,cut]
  rw [integral_sub_left_eq_self G volume a,domain,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  dsimp only [G,a]
  rw [← mul_assoc,← Real.exp_add,mul_sub,sub_eq_add_neg]

private theorem rescale (hd : Body D) (iq : IntegrableOn q D) (ph : 0 < h) (pl : 0 < l) :
    (∫ u in Ioi (0:ℝ), Real.exp (-u) * (A.column D q (h*u)/l)) =
      (∫ y in D, Real.exp ⟪h⁻¹ • n,y⟫ * q y) /
        (Real.exp (h⁻¹ * supportValue D 0 n) * h * l) := by
  let f (r : ℝ) := Real.exp (-(h⁻¹*r)) * A.column D q r
  have eq (u : ℝ) : Real.exp (-u) * (A.column D q (h*u)/l) = f (h*u)/l := by
    unfold f
    rw [inv_mul_cancel_left₀ ph.ne',mul_div_assoc]
  simp_rw [eq]
  rw [integral_div,A.disintegrate hd iq h⁻¹]
  have sc := integral_comp_mul_left_Ioi f 0 ph
  rw [mul_zero,smul_eq_mul] at sc
  rw [sc]
  unfold f
  field_simp

theorem moment (hd : Body D) (iq : IntegrableOn q D) (ph : 0 < h) (pl : 0 < l) :
    (∫ u in Ioi (0:ℝ), Real.exp (-u) * (A.column D q (h*u)/l)) =
      tiltedMean D n q h⁻¹ *
        ∫ u in Ioi (0:ℝ), Real.exp (-u) * rescaledChord D n h l u := by
  have oneInt : IntegrableOn (fun _ => (1:ℝ)) D :=
    integrableOn_const hd.compact.measure_lt_top.ne
  have id (u : ℝ) : rescaledChord D n h l u = A.column D (fun _ => 1) (h*u)/l := by
    rw [A.one hd,rescaledChord]
  simp_rw [id]
  rw [A.rescale hd iq ph pl,A.rescale hd oneInt ph pl,tiltedMean]
  simp only [mul_one]
  rw [show (∫ y in D, Real.exp ⟪h⁻¹ • n,y⟫) = laplace D (h⁻¹ • n) from rfl]
  have nz := (hd.laplace_pos (h⁻¹ • n)).ne'
  rw [← mul_div_assoc,div_mul_cancel₀ _ nz]

end ChordFrame
end Matheron.Contact
