import HexAxis
import TransformCoordinates
import IntervalExtrusion
import Mathlib.MeasureTheory.Integral.Prod

/-! In coordinates (a,s) = ((x-y)/4,(x+3y)/4), the hexagon has
vertical slices of half-length 1-|a|. Reflection of a reverses b. -/
open Set MeasureTheory Matheron.Liu
open scoped Real RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt.Turn
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "P" => ℝ × ℝ
local instance : (volume : Measure P).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
variable {S : Set X} {e : X ≃L[ℝ] P} {u v : X}

private def skew : P ≃L[ℝ] P :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => ((p.1-p.2)/4,(p.1+3*p.2)/4)
      invFun := fun p => (p.2+3*p.1,p.2-p.1)
      left_inv := by intro p; ext <;> dsimp <;> ring
      right_inv := by intro p; ext <;> dsimp <;> ring
      map_add' := by intro p q; ext <;> simp <;> ring
      map_smul' := by intro c p; ext <;> simp [smul_eq_mul] <;> ring }

private def strip : Set P :=
  {p | p.1 ∈ Icc (-(1/2)) (1/2) ∧ p.2 ∈ Icc (-(1-|p.1|)) (1-|p.1|)}

private theorem skew_hex : skew '' hex = strip := by
  have diamond (a b c : ℝ) : |a|+|b| ≤ c ↔ |a+b| ≤ c ∧ |a-b| ≤ c := by
    constructor
    · exact fun h => ⟨(abs_add_le _ _).trans h,(abs_sub _ _).trans h⟩
    rintro ⟨l,r⟩
    rw [abs_le] at l r
    rw [abs_eq_max_neg,abs_eq_max_neg,max_def,max_def]
    split_ifs <;> linarith
  ext ⟨a,s⟩
  have pull : (a,s) ∈ skew '' hex ↔ skew.symm (a,s) ∈ hex := by
    constructor
    · rintro ⟨z,hz,h⟩
      rw [← h,skew.symm_apply_apply]
      exact hz
    exact fun h => ⟨_,h,skew.apply_symm_apply _⟩
  rw [pull]
  change (|s-a| ≤ 1 ∧ |s+3*a|+|s-a| ≤ 2) ↔
    (-(1/2) ≤ a ∧ a ≤ 1/2) ∧ -(1-|a|) ≤ s ∧ s ≤ 1-|a|
  rw [diamond,← abs_le,← abs_le,le_sub_iff_add_le,diamond]
  simp only [abs_le]
  constructor <;> rintro ⟨⟨l,r⟩,⟨p,q⟩,⟨m,n⟩⟩ <;>
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

def hexSlice (b t : ℂ) (a : ℝ) :=
  Complex.exp (b*t*a*Complex.I) * Fibre.moment (t*Complex.I) (Icc (-(1-|a|)) (1-|a|))

def hexMoment (b t : ℂ) := ∫ a in Icc (-(1/2:ℝ)) (1/2), hexSlice b t a

theorem hexMoment_even (b t : ℂ) : hexMoment (-b) t = hexMoment b t := by
  have swap (a : ℝ) : hexSlice (-b) t a = hexSlice b t (-a) := by
    simp only [hexSlice,abs_neg,Complex.ofReal_neg,neg_mul,mul_neg]
  unfold hexMoment
  simp_rw [swap]
  simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (by norm_num : -(1/2:ℝ) ≤ 1/2)]
  rw [intervalIntegral.integral_comp_neg,neg_neg]

private def kernel (b t : ℂ) (p : P) :=
  Complex.exp (b*t*p.1*Complex.I + t*Complex.I*p.2)

private theorem strip_integral (k : IsCompact strip) (b t : ℂ) :
    (∫ p in strip, kernel b t p) = hexMoment b t := by
  have c : Continuous (kernel b t) := by unfold kernel; fun_prop
  have i : Integrable (strip.indicator (kernel b t)) ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff k.measurableSet).mpr (c.continuousOn.integrableOn_compact k)
  rw [Measure.volume_eq_prod,← integral_indicator k.measurableSet,integral_prod _ i,
    hexMoment,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with a
  by_cases ha : a ∈ Icc (-(1/2:ℝ)) (1/2)
  · rw [indicator_of_mem ha,hexSlice,Fibre.moment,← integral_const_mul,
      ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with s
    by_cases hs : s ∈ Icc (-(1-|a|)) (1-|a|)
    · rw [indicator_of_mem (show (a,s) ∈ strip from ⟨ha,hs⟩),indicator_of_mem hs,
        kernel,Complex.exp_add]
    rw [indicator_of_notMem (show (a,s) ∉ strip from fun h => hs h.2),indicator_of_notMem hs]
  rw [indicator_of_notMem ha]
  exact integral_eq_zero_of_ae (.of_forall fun s =>
    indicator_of_notMem (show (a,s) ∉ strip from fun h => ha h.1) _)

private theorem sector_eval (f : SideFrame S e u v) (b t : ℂ) (z : X) :
    sectorAxis u v b t z = b*t*(skew (e z)).1*Complex.I + t*Complex.I*(skew (e z)).2 := by
  change ((1+b)*t/4/(π:ℂ)) * ((π:ℂ)*Complex.I*(⟪u,z⟫:ℂ)) +
    (((↑(0:ℕ):ℂ)*π + (3-b)*t/4)/π) * ((π:ℂ)*Complex.I*(⟪v,z⟫:ℂ)) =
    b*t*((((e z).1-(e z).2)/4:ℝ):ℂ)*Complex.I + t*Complex.I*((((e z).1+3*(e z).2)/4:ℝ):ℂ)
  rw [f.first,f.second]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

theorem SideFrame.hex_transform (f : SideFrame S e u v) (body : Body S) (shape : e '' S = hex) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ b t : ℂ,
      exponentialTransform S (sectorAxis u v b t) = c * hexMoment b t := by
  let g := e.trans skew
  have eq : g '' S = strip := by
    change (fun z => skew (e z)) '' S = _
    rw [← image_image skew e S,shape,skew_hex]
  obtain ⟨c,nz,lin⟩ := Fibre.linear_laplace g
  refine ⟨c,nz,fun b t => ?_⟩
  let w := (sectorAxis u v b t).comp g.symm.toContinuousLinearMap
  have pull : sectorAxis u v b t = w.comp g.toContinuousLinearMap := by
    ext1 z
    change _ = sectorAxis u v b t (g.symm (g z))
    rw [g.symm_apply_apply]
  have ev (p : P) : Complex.exp (w p) = kernel b t p := by
    obtain ⟨z,rfl⟩ := g.surjective p
    change Complex.exp (sectorAxis u v b t (g.symm (g z))) = _
    rw [g.symm_apply_apply,sector_eval f]
    rfl
  have ks : IsCompact strip := eq ▸ body.compact.image g.continuous
  rw [pull,lin body.compact w,eq,Fibre.laplace]
  simp_rw [ev]
  rw [strip_integral ks]

end Matheron.DoubleTilt.Turn
