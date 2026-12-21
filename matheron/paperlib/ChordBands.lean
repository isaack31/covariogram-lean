import KnotParity
import PlanarZeroSet
import VertexPhases
import RadialBodies

/-! The integer hits give vertex phases. In a direction missing all
such hits, strict alternating signs force a root in every open band,
so the quartet estimate excludes every nonreal Fourier zero. -/
open Set MeasureTheory ConvexBody Matheron.FourRays Matheron.Corner Matheron.Boundary
  Matheron.Mean Matheron.Liu Matheron.Spectrum
open scoped Real Pointwise RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Matheron.DoubleTilt

variable {K : Figure} {w : Plane}

theorem extreme_image {S : Set Plane} (e : Plane ≃L[ℝ] (ℝ × ℝ))
    {p : Plane} (hp : p ∈ S.extremePoints ℝ) :
    e p ∈ (e '' S).extremePoints ℝ := by
  refine ⟨mem_image_of_mem e hp.1,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ⟨a,b,ha,hb,h,id⟩
  exact congrArg e (hp.2 hx hy ⟨a,b,ha,hb,h,e.injective (by rw [map_add,map_smul,map_smul]; exact id)⟩)

theorem radial_real_parameter (S : Set Plane) (w : Plane) (t : ℝ) :
    radialValue (exponentialTransform S) w t = Fibre.laplace S (frequency w t) := by
  have eq : (t:ℂ) • fourierAxis w = frequency w t := by
    unfold fourierAxis Spectrum.frequency
    rw [smul_smul,Complex.ofReal_mul]
    congr 1
    ring
  unfold radialValue
  rw [eq]
  rfl

theorem unit_grid (body : Body (K : Set Plane)) (sym : -(K : Set Plane) = K)
    (hw : K.innerSupportFun w = 1) (j : ℕ) (hj : 0 < j) :
    (-1:ℝ)^j * (radialValue (exponentialTransform (K : Set Plane)) w j).re ≤ 0 ∧
    (radialValue (exponentialTransform (K : Set Plane)) w j = 0 →
      (j:ℝ) • w ∈ vertexPhases ((K : Set Plane).extremePoints ℝ)) := by
  obtain ⟨_,e,axis,panel,c,pc,eq⟩ := axis_profile body sym (unit_nonzero hw)
  have line := eq j
  rw [hw,one_mul] at line
  rw [← Complex.ofReal_natCast,radial_real_parameter,line,Complex.ofReal_re,Complex.ofReal_eq_zero]
  have sign := panel.grid_weight j hj
  constructor
  · rw [mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos pc.le sign.1
  intro zero
  refine ⟨j,fun p hp => ?_⟩
  obtain ⟨k,ek⟩ := panel.extreme_phase j hj ((mul_eq_zero.mp zero).resolve_left pc.ne')
    (extreme_image e hp)
  rw [axis,hw,div_one] at ek
  exact ⟨k,by rw [real_inner_smul_left,Int.cast_natCast]; exact ek⟩

private theorem band_roots (body : Body (K : Set Plane)) (sym : -(K : Set Plane) = K)
    (hw : K.innerSupportFun w = 1)
    (free : ∀ j : ℕ, 0 < j → radialValue (exponentialTransform (K : Set Plane)) w j ≠ 0) :
    ∃ r : ℕ → ℝ, InBands r ∧
      ∀ j, exponentialTransform (K : Set Plane) (imaginary (r j) • axis w) = 0 := by
  let F (t : ℝ) := radialValue (exponentialTransform (K : Set Plane)) w t
  have ct : Continuous F := by
    have a : Continuous (exponentialTransform (K : Set Plane)) :=
      continuous_iff_continuousAt.mpr fun x => (transform_entire body x (mem_univ _)).continuousAt
    exact a.comp (Complex.continuous_ofReal.smul continuous_const)
  have real (t : ℝ) : ((F t).re:ℂ) = F t := by
    obtain ⟨_,e,_,_,c,_,eq⟩ := axis_profile body sym (unit_nonzero hw)
    unfold F
    rw [radial_real_parameter,eq,Complex.ofReal_re]
  have sign (j : ℕ) (hj : 0 < j) : (-1:ℝ)^j * (F j).re < 0 := by
    refine lt_of_le_of_ne (unit_grid body sym hw j hj).1 fun eq => free j hj ?_
    have zero := (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (by norm_num))
    change F j = 0
    rw [← real,zero,Complex.ofReal_zero]
  have step (n : ℕ) : ∃ t ∈ Ioo ((n:ℝ)+1) ((n:ℝ)+2),
      exponentialTransform (K : Set Plane) (imaginary t • axis w) = 0 := by
    let g (t : ℝ) := (-1:ℝ)^(n+1) * (F t).re
    have lo : g (n+1) < 0 := by simpa [g] using sign (n+1) (by omega)
    have hi : 0 < g (n+2) := by
      have h := sign (n+1+1) (by omega)
      rw [pow_succ,Nat.cast_succ,Nat.cast_succ,show (n:ℝ)+1+1 = n+2 by ring] at h
      unfold g
      linarith only [h]
    have cg : Continuous g := continuous_const.mul (Complex.continuous_re.comp ct)
    obtain ⟨t,mem,hit⟩ := intermediate_value_Ioo (by linarith : (n:ℝ)+1 ≤ n+2)
      cg.continuousOn (show (0:ℝ) ∈ Ioo _ _ from ⟨lo,hi⟩)
    have zero : (F t).re = 0 := (mul_eq_zero.mp hit).resolve_left (pow_ne_zero _ (by norm_num))
    refine ⟨t,mem,?_⟩
    change Fibre.laplace (K : Set Plane) (frequency w t) = 0
    rw [← radial_real_parameter]
    exact (real t).symm.trans (by rw [zero,Complex.ofReal_zero])
  choose r hr eq using step
  exact ⟨r,hr,eq⟩

theorem real_off_grid (body : Body (K : Set Plane)) (sym : -(K : Set Plane) = K)
    (hw : K.innerSupportFun w = 1)
    (free : ∀ j : ℕ, 0 < j → radialValue (exponentialTransform (K : Set Plane)) w j ≠ 0)
    (z : ℂ) (root : radialValue (exponentialTransform (K : Set Plane)) w z = 0) :
    (z.re:ℂ) = z := by
  obtain ⟨r,bounds,roots⟩ := band_roots body sym hw free
  have phys : bar (axis w) = axis w := by rw [← point_zero,← point_bar,neg_zero]
  have kill {v : ℂ} (e : exponentialTransform (K : Set Plane) (v • axis w) = 0) :
      Liu.ray (K : Set Plane) (axis w) v = 0 := by rw [Liu.ray,e,mul_zero]
  unfold radialValue fourierAxis at root
  rw [smul_smul] at root
  have x := only_imaginary (unit_laplace body sym hw)
    (fun v => by rw [Liu.ray,Liu.ray,even_line body sym])
    (fun v => by
      simpa only [phys,Complex.conj_conj] using ray_conj (K : Set Plane) (axis w) (conj v))
    bounds (fun j => kill (roots j)) (kill root)
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,zero_sub,neg_eq_zero] at x
  have iz := (mul_eq_zero.mp x).resolve_right Real.pi_ne_zero
  apply Complex.ext <;> simp [iz]

end Matheron.DoubleTilt
