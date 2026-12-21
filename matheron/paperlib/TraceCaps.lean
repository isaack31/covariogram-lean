import CapColumns
import FrontDensity
import BoundaryDensity
import CylinderBounds

/-! A boundary trace of full linear density fills almost all of the cap.
Use a fixed rectangle at positive depth, then a smaller one in the cap.
The estimate holds independently of the eccentricity of that cap. -/
open Set MeasureTheory Filter Metric Matheron.Surface
open scoped ENNReal Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Axes" => OrthonormalBasis (Fin 2) ℝ X
variable {D : Set X} {p n : X}

open Matheron.Boundary
variable {F : Set X}

private theorem cap_rectangle_lower (hd : Body D) (A : ArcChart) (shear : A.q = 0)
    {h l u : ℝ} (ph : 0 < h) (le : l ≤ u)
    (rect : Icc l u ×ˢ Icc (h/4) (3*h/4) ⊆ A.coords '' Caps.cap hd n h) :
    (u-l)*(h/2) ≤ volume.real (Caps.cap hd n h) := by
  let R := (fun y : X => (⟪A.e 0,y-A.p⟫,⟪A.e 1,A.p-y⟫)) ⁻¹'
    (Icc l u ×ˢ Icc (h/4) (h/4+h/2))
  have sub : R ⊆ Caps.cap hd n h := by
    intro x hx
    have mem : A.coords x ∈ Icc l u ×ˢ Icc (h/4) (3*h/4) := by
      rw [show 3*h/4 = h/4+h/2 by ring]
      simpa only [ArcChart.coords,ArcChart.abscissa,ArcChart.depth,shear,zero_mul,add_zero,R,mem_preimage]
        using hx
    obtain ⟨y,hy,e⟩ := rect mem
    have d := A.dist_sq y x
    obtain ⟨a,b⟩ := Prod.mk.inj e
    rw [a,b,sub_self,sub_self,mul_zero,sub_zero] at d
    have eq : y = x := dist_eq_zero.mp (by nlinarith only [d])
    exact eq ▸ hy
  have cmp := measureReal_mono (μ := volume) sub
    (Caps.cap_body hd n ph).compact.measure_lt_top.ne
  have eq := normal_cylinder_volume A.e A.p (Icc l u) (h/4) (h/2)
  change volume R = _ at eq
  rwa [measureReal_def,eq,Real.volume_Icc,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (sub_nonneg.mpr le),ENNReal.toReal_ofReal (by positivity)] at cmp

private theorem cap_missing (hd : Body D) (A : ArcChart) (shear : A.q = 0)
    (axis : A.e 1 = n) (hp : A.p ∈ D) (peak : supportsAt D A.p n)
    {h r : ℝ} (ph : 0 < h)
    (lift : A.abscissa '' (Caps.cap hd n h \ F) ⊆
      A.abscissa '' ((frontier D \ F) ∩ closedBall A.p r)) :
    volume.real (Caps.cap hd n h \ F) ≤
      (μH[1] ((frontier D \ F) ∩ closedBall A.p r)).toReal * h := by
  let S := (frontier D \ F) ∩ closedBall A.p r
  let U := Caps.cap hd n h \ F
  have map (x : X) (hx : x ∈ U) : ∃ z ∈ S, ⟪A.e 0,z-A.p⟫ = ⟪A.e 0,x-A.p⟫ := by
    obtain ⟨z,hz,eq⟩ := lift (mem_image_of_mem _ hx)
    exact ⟨z,hz,by simpa only [ArcChart.abscissa,shear,zero_mul,add_zero] using eq⟩
  have depth (x : X) (hx : x ∈ U) : ⟪A.e 1,A.p-x⟫ ∈ Icc (0:ℝ) h := by
    change A.depth x ∈ _
    rw [column_depth hd A axis hp peak]
    exact ⟨Caps.depth_nonneg hd n hx.1.1,hx.1.2⟩
  have fin := (boundary_linear_growth hd).1
  have finite : μH[1] S ≠ ⊤ := by
    have m : (μH[1] : Measure X) (frontier D) ≠ ⊤ := by
      let _ := fin
      simpa using measure_ne_top ((μH[1] : Measure X).restrict (frontier D)) univ
    exact ne_top_of_le_ne_top m (measure_mono (fun _ hx => hx.1.1))
  have cmp := ENNReal.toReal_mono (ENNReal.mul_ne_top finite ENNReal.ofReal_ne_top)
    (projected_cylinder_le A.e A.p map depth)
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal ph.le] at cmp

def FullTrace (D F : Set X) (p : X) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
    (μH[1] ((frontier D \ F) ∩ closedBall p r)).toReal ≤ ε*r

theorem FullTrace.capDensity (hd : Body D) (A : ArcChart) (shear : A.q = 0)
    (axis : A.e 1 = n) (hp : A.p ∈ D) (peak : supportsAt D A.p n)
    (reg : RegularPole D A.p n) (cv : Convex ℝ F)
    (rect : ∃ d > (0:ℝ), ∃ η > (0:ℝ), ∀ u : ℝ, |u| ≤ η → (u,d) ∈ A.coords '' F)
    (density : FullTrace D F A.p) : CapDensity hd n F := by
  obtain ⟨lim,cols⟩ := cap_columns hd A shear axis hp peak reg cv rect
  have twice : Tendsto (fun h => 2 * capRadius hd A n h) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [mul_zero] using (tendsto_nhdsWithin_iff.mp lim).1.const_mul 2
    filter_upwards [(tendsto_nhdsWithin_iff.mp lim).2] with h hh
    exact mul_pos (show (0:ℝ) < 2 by norm_num) (show 0 < capRadius hd A n h from hh)
  intro ε pe
  filter_upwards [self_mem_nhdsWithin,cols,twice.eventually (density (ε/16) (by positivity))]
    with h ph col bd
  obtain ⟨large,_,lift,l,u,len,sub⟩ := col
  have pos : 0 < h := ph
  have le : l ≤ u := by linarith
  have lo := cap_rectangle_lower hd A shear pos le sub
  rw [len] at lo
  apply (cap_missing hd A shear axis hp peak pos lift).trans
  exact (mul_le_mul_of_nonneg_right bd pos.le).trans (by
    linarith only [mul_le_mul_of_nonneg_left lo pe.le])

end Matheron.Contact.Facet
