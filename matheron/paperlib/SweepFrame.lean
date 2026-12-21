import VerticalWindows
import SlabScaling
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Calibration of the ambient sweep in a possibly non-isometric frame.
The two normalized frequencies have the same phase product as the
projected ones. The reciprocal Jacobian uses the convention of SlabScaling. -/
open Set MeasureTheory Filter Matheron.Boundary
open scoped RealInnerProductSpace Topology NNReal unitInterval
noncomputable section
namespace Matheron.Contact
open Matheron.Liu Matheron.Contact.Oscillation
local notation "X₆" => EuclideanSpace ℝ (Fin 6)
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "V" => (X₆ →L[ℝ] ℂ)
local notation "Frame" => (X₆ ≃L[ℝ] (X × Y))
variable {K : Set X₆} {D : Set X} {e : Frame} {n : X} {ρ : ℂ}
    {h l : ℕ → ℝ} {w : ℕ → ℂ} {H : ℝ} {N : NormalSweep K Y ρ}

def sweepBase (e : Frame) : X →L[ℝ] X₆ :=
  ContinuousLinearMap.adjoint ((ContinuousLinearMap.fst ℝ X Y).comp e.toContinuousLinearMap)

def sweepLift (e : Frame) : Y →L[ℝ] X₆ :=
  ContinuousLinearMap.adjoint ((ContinuousLinearMap.snd ℝ X Y).comp e.toContinuousLinearMap)

theorem sweepBase_pair (e : Frame) (n : X) (x : X₆) :
    ⟪sweepBase e n,x⟫ = ⟪n,(e x).1⟫ := by
  rw [sweepBase,ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem sweepLift_pair (e : Frame) (ξ : Y) (x : X₆) :
    ⟪sweepLift e ξ,x⟫ = ⟪ξ,(e x).2⟫ := by
  rw [sweepLift,ContinuousLinearMap.adjoint_inner_left]
  rfl

def sweepTangent (A : ArcChart) : X := A.e 0 - A.q • A.e 1

theorem sweepTangent_pair (A : ArcChart) (y : X) :
    ⟪sweepTangent A,y-A.p⟫ = A.abscissa y := by
  simp only [sweepTangent,ArcChart.abscissa,ArcChart.depth,inner_sub_left,
    real_inner_smul_left,inner_sub_right]
  ring

def sweepFrame (e : Frame) (A B : ArcChart) (l : ℕ → ℝ) (z : ℕ → V) : CapFrame X₆ where
  seed := z
  first := fun _ => e.symm (A.p,0)
  second := fun _ => e.symm (B.p,0)
  tangent := fun j => (-(2*Real.pi*l j)⁻¹) • sweepBase e (sweepTangent A)

structure SweepCalibration {K : Set X₆} {ρ : ℂ} (N : NormalSweep K Y ρ)
    (e : Frame) (n : X) (H : ℝ) (h l : ℕ → ℝ) (w : ℕ → ℂ) : Prop where
  scale : ∀ j, N.scale j = ((ChordFrame.jac e : ℝ) * h j * l j)⁻¹
  product : ∀ j, N.rate j * N.width j = (w j).im * H
  shift : ∀ (j : ℕ) (Z : ℂ), (Z/(N.width j:ℂ)) • Liu.axis (N.normal j) =
    (Z/(H:ℂ)) • baseAxis e n
  vertical : ∀ (ξ : Y) (x : X₆), ⟪N.lift ξ,x⟫ = ⟪ξ,(e x).2⟫

private theorem projected_support (hk : Body K) (hd : Body D)
    (proj : Prod.fst '' (e '' K) = D) {m : X₆} {b : ℝ} (hb : 0 ≤ b)
    (rel : ∀ x : X₆, ⟪m,x⟫ = b * ⟪n,(e x).1⟫) :
    supportValue K 0 m = b * supportValue D 0 n := by
  apply le_antisymm
  · obtain ⟨x,hx,eq,_⟩ := hk.max_support 0 m
    rw [eq,sub_zero,rel]
    have mem : (e x).1 ∈ D := proj.le (mem_image_of_mem Prod.fst (mem_image_of_mem e hx))
    have up := hd.le_support 0 n mem
    rw [sub_zero] at up
    exact mul_le_mul_of_nonneg_left up hb
  obtain ⟨y,hy,eq,_⟩ := hd.max_support 0 n
  obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := proj.ge hy
  have up := hk.le_support 0 m hx
  rw [sub_zero,rel] at up
  rw [eq,sub_zero]
  exact up

theorem calibrated_sweep (hk : Body K) (hd : Body D) (proj : Prod.fst '' (e '' K) = D)
    (unit : ‖n‖ = 1) (sc : ThinScales h l)
    (high : Tendsto (fun j => (w j).im) atTop atTop)
    (phase : Tendsto (fun j => E ((w j).im * normalWidth D n))
      atTop (𝓝 (ρ/(‖ρ‖:ℂ)))) :
    ∃ N : NormalSweep K Y ρ, SweepCalibration N e n (normalWidth D n) h l w := by
  let b := ‖sweepBase e n‖
  let m := b⁻¹ • sweepBase e n
  let H := normalWidth D n
  have ph : 0 < H := (middle_chord hd unit).1
  have nz : sweepBase e n ≠ 0 := by
    intro eq
    have a := sweepBase_pair e n (e.symm (n,0))
    rw [eq,inner_zero_left,e.apply_symm_apply] at a
    change 0 = ⟪n,n⟫ at a
    rw [real_inner_self_eq_norm_sq,unit] at a
    norm_num at a
  have pb : 0 < b := norm_pos_iff.mpr nz
  have rel (x : X₆) : ⟪m,x⟫ = b⁻¹ * ⟪n,(e x).1⟫ := by
    rw [show m = b⁻¹ • sweepBase e n from rfl,real_inner_smul_left,sweepBase_pair]
  have back (x : X₆) : ⟪-m,x⟫ = b⁻¹ * ⟪-n,(e x).1⟫ := by
    rw [inner_neg_left,rel,inner_neg_left,mul_neg]
  have width : H/b = supportValue K 0 m + supportValue K 0 (-m) := by
    rw [projected_support hk hd proj (inv_nonneg.mpr pb.le) rel,
      projected_support hk hd proj (inv_nonneg.mpr pb.le) back,← mul_add,inv_mul_eq_div]
    rfl
  have prod (j : ℕ) : b*(w j).im * (H/b) = (w j).im * H := by
    field_simp
  have phase' : Tendsto (fun j => Complex.exp (↑(-(b*(w j).im) * (H/b)) * Complex.I))
      atTop (𝓝 (ρ/(‖ρ‖:ℂ))) := by
    simp only [neg_mul,prod]
    exact phase
  have pj := ChordFrame.jac_pos e
  have shrink : Tendsto (fun j => (ChordFrame.jac e : ℝ) * h j * l j)
      atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun j => ?_⟩
    · simpa only [mul_zero] using ((sc.small.const_mul (ChordFrame.jac e : ℝ)).mul sc.narrow)
    exact mul_pos (mul_pos pj (sc.height j)) (sc.width j)
  let S : NormalSweep K Y ρ :=
    { normal := fun _ => m
      unit := fun _ => norm_smul_inv_norm (𝕜 := ℝ) nz
      lift := sweepLift e
      rate := fun j => b*(w j).im
      high := high.const_mul_atTop pb
      scale := fun j => ((ChordFrame.jac e : ℝ) * h j * l j)⁻¹
      large := tendsto_inv_nhdsGT_zero.comp shrink
      width := fun _ => H/b
      width_eq := fun _ => width
      positive := fun _ => div_pos ph pb
      phase := phase' }
  refine ⟨S,fun _ => rfl,prod,?_,sweepLift_pair e⟩
  intro j Z
  ext1 x
  change Z / (↑(H/b):ℂ) * (⟪m,x⟫:ℂ) = Z / (H:ℂ) * (⟪n,(e x).1⟫:ℂ)
  rw [rel,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_div]
  have b0 := Complex.ofReal_ne_zero.mpr pb.ne'
  have h0 := Complex.ofReal_ne_zero.mpr ph.ne'
  field_simp

def sweepAxis (e : Frame) (A : ArcChart) (v : V) (b : ℂ) (r m s : ℝ) : V :=
  v + (b + (r:ℂ)⁻¹*Complex.I) • baseAxis e (A.e 1) +
    (Complex.I * (s:ℂ) / (m:ℂ)) • baseAxis e (sweepTangent A)

/-- Local coordinates for either row. The first summand is the oscillating
factor and the second is the affine exponent in the slab chart. -/
theorem sweepAxis_phase (e : Frame) (A : ArcChart) (v : V) (b : ℂ) (r m s : ℝ) (x : X₆) :
    sweepAxis e A v b r m s (x-e.symm (A.p,0)) =
      (↑(-(A.depth (e x).1/r - s*(A.abscissa (e x).1/m))):ℂ) * Complex.I +
      (v (x-e.symm (A.p,0)) - b * (A.depth (e x).1:ℂ)) := by
  let o := e.symm (A.p,0)
  have a : (e (x-o)).1 = (e x).1 - A.p := by
    rw [map_sub,show o = e.symm (A.p,0) from rfl,e.apply_symm_apply]
    rfl
  have d : ⟪A.e 1,(e (x-o)).1⟫ = -A.depth (e x).1 := by
    rw [a,ArcChart.depth,← inner_neg_right,neg_sub]
  change v (x-o) + (b + (r:ℂ)⁻¹*Complex.I) * (⟪A.e 1,(e (x-o)).1⟫:ℂ) +
    (Complex.I * (s:ℂ) / (m:ℂ)) * (⟪sweepTangent A,(e (x-o)).1⟫:ℂ) = _
  rw [d,a,sweepTangent_pair]
  change _ = _ + (v (x-o) - b * (A.depth (e x).1:ℂ))
  push_cast
  simp only [div_eq_mul_inv]
  ring

private theorem unit_imaginary {x r : ℝ} (unit : x*r = 1) : x = r⁻¹ := by
  have nz : r ≠ 0 := by
    intro eq
    rw [eq,mul_zero] at unit
    exact zero_ne_one unit
  apply mul_right_cancel₀ nz
  rw [unit,inv_mul_cancel₀ nz]

namespace SweepCalibration
variable (c : SweepCalibration N e n H h l w)
include c

theorem argument (A B : ArcChart) (z : ℕ → V) (j : ℕ) (pl : 0 < l j)
    (t : ℝ) (u : I) (Z : ℂ) :
    let F := sweepFrame e A B l z
    F.argument N (fun i => t • F.tangent i) j u Z =
      z j + (Complex.I * (↑((u:ℝ)*t):ℂ) / (l j:ℂ)) • baseAxis e (sweepTangent A)
        - (Z/(H:ℂ)) • baseAxis e n := by
  intro F
  have tan (x : X₆) :
      ⟪t • F.tangent j,x⟫ = t * (-(2*Real.pi*l j)⁻¹ * ⟪sweepTangent A,(e x).1⟫) := by
    change ⟪t • ((-(2*Real.pi*l j)⁻¹) • sweepBase e (sweepTangent A)),x⟫ = _
    rw [real_inner_smul_left,real_inner_smul_left,sweepBase_pair]
  have eq : (u:ℝ) • point (t • F.tangent j) 0 =
      (Complex.I * (↑((u:ℝ)*t):ℂ) / (l j:ℂ)) • baseAxis e (sweepTangent A) := by
    ext1 x
    change (u:ℝ) • (point (t • F.tangent j) 0 x) =
      (Complex.I * (↑((u:ℝ)*t):ℂ) / (l j:ℂ)) * (⟪sweepTangent A,(e x).1⟫:ℂ)
    rw [Complex.real_smul,point_apply,inner_zero_left,tan]
    push_cast
    have np := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have nl := Complex.ofReal_ne_zero.mpr pl.ne'
    field_simp
    ring
  rw [CapFrame.argument,eq,c.shift]
  rfl

/-- The reflected row uses the same slope and the same bounded real
coefficient. The perturbing covector changes sign. -/
theorem phases (A B : ArcChart) (an : A.e 1 = n) (bn : B.e 1 = -n)
    (shear : A.q = B.q) (flip : B.e 0 = -A.e 0)
    (z : ℕ → V) (j : ℕ) (pl : 0 < l j) (unit : (w j).im * h j = 1)
    (v : V) (seed : z j = v + w j • baseAxis e n) (t : ℝ) (u : I) (Z : ℂ) :
    let F := sweepFrame e A B l z
    let argValue := F.argument N (fun i => t • F.tangent i) j u Z
    let b := ((w j).re:ℂ) - Z/(H:ℂ)
    argValue = sweepAxis e A v b (h j) (l j) ((u:ℝ)*t) ∧
      -argValue = sweepAxis e B (-v) b (h j) (l j) ((u:ℝ)*t) := by
  intro F argValue b
  have eq : argValue = sweepAxis e A v b (h j) (l j) ((u:ℝ)*t) := by
    have wi := Complex.re_add_im (w j)
    rw [unit_imaginary unit,Complex.ofReal_inv] at wi
    rw [← wi] at seed
    have arg := c.argument A B z j pl t u Z
    change argValue = _ at arg
    rw [arg,seed,sweepAxis,an]
    ext1 x
    simp only [_root_.add_apply,_root_.sub_apply,
      _root_.smul_apply,smul_eq_mul,b]
    ring
  refine ⟨eq,?_⟩
  have rev : sweepTangent B = -sweepTangent A := by
    simp only [sweepTangent,flip,an,bn,← shear,smul_neg]
    abel
  have minus (x : X) : baseAxis e (-x) = -baseAxis e x := by
    ext1 y
    change (⟪-x,(e y).1⟫:ℂ) = -(⟪x,(e y).1⟫:ℂ)
    rw [inner_neg_left,Complex.ofReal_neg]
  rw [eq]
  simp only [sweepAxis,an,bn,rev,minus,smul_neg]
  abel

end SweepCalibration
end Matheron.Contact
