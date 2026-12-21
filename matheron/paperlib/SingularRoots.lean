import PolygonSide
import ChordBands
import ConcaveChord
import PlanarRadius
import Mathlib.Analysis.Complex.RealDeriv

/-! A singular real Fourier zero lies on the vertex phase grid.
The normalized profile has a strictly positive quotient slope at
every zero off the sine grid. -/
open Set MeasureTheory Filter Real Matheron.Liu Matheron.FourRays
  Matheron.Boundary Matheron.Corner Matheron.Spectrum
open scoped Pointwise RealInnerProductSpace Topology
noncomputable section
namespace Matheron.DoubleTilt.Turn
local notation "X" => EuclideanSpace ℝ (Fin 2)

private theorem sine_at_stationary {p : ℝ → ℝ} (reg : RegularChord p)
    {T c : ℝ} (pt : 0 < T) (pc : 0 < c)
    (zero : profileRay p T = 0)
    (flat : deriv (fun s => c * profileRay p (s*T)) 1 = 0) : sin T = 0 := by
  by_contra nz
  obtain ⟨d,ρ,hd,sf,hi,supp,mass,_,eq⟩ := reg.data
  rw [eq] at zero flat
  have near : ∀ᶠ s in 𝓝 T, sin s ≠ 0 := continuous_sin.continuousAt.eventually_ne nz
  obtain ⟨ε,pos,good⟩ := Metric.mem_nhds_iff.mp near
  have sec (y : ℝ) (lt : T < y) (up : y < T+ε) :=
    chord_secant_of_no_pole d hi supp (fun s hs =>
      good (show s ∈ Metric.ball T ε by
        rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith only [hs.2,up])) lt
  have m := add_pos_of_nonneg_of_pos hd (half_pos (chord_moment_pos hi supp mass))
  have diff := chordRay_differentiable d hi T
  have low := slope_at_chord_root (lt_add_of_pos_right T pos) nz zero diff sec
  have ne := (mul_ne_zero_iff.mp (m.trans_le low).ne').2
  have chain := (diff.hasDerivAt.comp_of_eq 1 (hasDerivAt_mul_const T) (one_mul T).symm).const_mul c
  exact (mul_ne_zero pc.ne' (mul_ne_zero ne pt.ne')) (chain.deriv.symm.trans flat)

private theorem singular_axis {S : Set X} (body : Body S) (sym : -S = S)
    (bad : ¬ FourHull S) (ξ : X)
    (hit : exponentialTransform S (fourierAxis ξ) = 0)
    (sing : fderiv ℂ (exponentialTransform S) (fourierAxis ξ) = 0) :
    ξ ∈ vertexPhases (S.extremePoints ℝ) := by
  by_cases nx : ξ = 0
  · exact ⟨0,fun _ _ => ⟨0,by simp [nx]⟩⟩
  let K := Surface.body body
  let h := K.innerSupportFun ξ
  obtain ⟨ph,e,axis,panel,c,pc,eq⟩ := axis_profile (K := K) body sym nx
  change 0 < h at ph
  let p := width (e '' S)
  have reg : RegularChord p := panel.regular (fun f => bad (pull_hull e f))
  have line (t : ℝ) : radialValue (exponentialTransform S) ξ t =
      ↑(c * profileRay p (t*(h*π))) := (radial_real_parameter S ξ t).trans (eq t)
  have zero : profileRay p (h*π) = 0 := by
    have a := line 1
    rw [Complex.ofReal_one,radialValue,one_smul,hit,one_mul] at a
    exact (mul_eq_zero.mp (Complex.ofReal_eq_zero.mp a.symm)).resolve_left pc.ne'
  have dz : HasDerivAt (radialValue (exponentialTransform S) ξ) (0:ℂ) ((1:ℝ):ℂ) := by
    have d := (transform_entire body (fourierAxis ξ) (mem_univ _)).differentiableAt.hasFDerivAt
    have t := (hasDerivAt_id' ((1:ℝ):ℂ)).smul_const (fourierAxis ξ)
    have r := d.comp_hasDerivAt_of_eq ((1:ℝ):ℂ) t (by rw [Complex.ofReal_one,one_smul])
    rw [sing] at r
    exact r
  have flat : deriv (fun s => c * profileRay p (s*(h*π))) 1 = 0 := by
    have same : (fun t : ℝ => (radialValue (exponentialTransform S) ξ t).re) =
        fun t => c * profileRay p (t*(h*π)) := by
      funext t
      rw [line,Complex.ofReal_re]
    rw [← same]
    exact dz.real_of_complex.deriv
  have sine := sine_at_stationary reg (mul_pos ph pi_pos) pc zero flat
  obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp sine
  have he : (j:ℝ) = h := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    linarith only [hj]
  have pj : 0 < j := by exact_mod_cast he.trans_gt ph
  have level : (j.toNat:ℝ) = h := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg pj.le,he]
  rw [← level] at zero
  refine ⟨j,fun x hx => ?_⟩
  obtain ⟨n,en⟩ := panel.extreme_phase j.toNat (by omega) zero (extreme_image e hx)
  rw [axis,level] at en
  change h * (⟪ξ,x⟫ / h) = h + 2*n at en
  rw [mul_div_cancel₀ _ ph.ne'] at en
  exact ⟨n,by rw [he]; exact en⟩

theorem singular_phases {S : Set X} (body : Body S) (sym : -S = S)
    (bad : ¬ FourHull S) (u v : X) : SingularPhases S u v := by
  intro w z hit sing
  have axis_eq : coord u v 0 w z = fourierAxis ((w/π) • u + (z/π) • v) := by
    ext1 x
    have ax (q : X) : axis q x = (⟪q,x⟫:ℂ) := rfl
    simp only [coord,fourierAxis,add_apply,smul_apply,
      smul_eq_mul,ax,inner_add_left,real_inner_smul_left]
    push_cast
    ring
  rw [axis_eq] at hit sing
  exact singular_axis body sym bad _ hit sing

end Matheron.DoubleTilt.Turn
