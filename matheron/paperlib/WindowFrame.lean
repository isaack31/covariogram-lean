import BoundaryShell
import TangentWindow

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal Pointwise
noncomputable section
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

/-- The probability-zero set of grazing rays is removed for each fixed
displacement. The ray can be radial or normal. -/
theorem window_ae (b : S → V) (hb : ∀ᵐ u ∂B.law, ⟪B.dir u,b u⟫ = 1) (v : V) (R : ℝ) :
    ∀ᵐ z ∂B.law.prod (volume.restrict (Ioo 0 R)),
      ∀ᶠ t : ℝ in 𝓝[>] 0,
        Exit.test K (t • v) (B.point z.1 - t • (z.2 • b z.1)) =
          if z.2 < |⟪B.dir z.1,v⟫| then 1 else 0 := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 R)
  have diff : ∀ᵐ z ∂B.law.prod μ, z.2 ≠ |⟪B.dir z.1,v⟫| := by
    have m : Measurable (fun z : S × ℝ => |⟪B.dir z.1,v⟫|) :=
      (show Continuous (fun w : V => |⟪w,v⟫|) by fun_prop).measurable.comp
        (B.measurable_dir.comp measurable_fst)
    apply (Measure.ae_prod_iff_ae_ae (μ := B.law) (ν := μ)
      (p := fun z => z.2 ≠ |⟪B.dir z.1,v⟫|) (measurableSet_eq_fun measurable_snd m).compl).mpr
    filter_upwards with u
    exact μ.ae_ne _
  have ps : ∀ᵐ z ∂B.law.prod μ, 0 < z.2 := by
    exact Measure.quasiMeasurePreserving_snd.ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ h => h.1)
  have up : QuasiMeasurePreserving Prod.fst (B.law.prod μ) B.law :=
    Measure.quasiMeasurePreserving_fst
  filter_upwards [diff,ps,up.ae hb,up.ae B.regular,up.ae B.contact] with z d hz b' reg c
  apply Windows.window hK (B.inside z.1) (B.dir_unit z.1) _ _ b' v hz d
  · rw [Caps.depth,real_inner_comm]
    exact sub_eq_zero.mpr c.symm
  · intro w hw h
    apply reg w hw
    intro y hy
    have k := Caps.depth_nonneg hK w hy
    unfold Caps.depth at k h
    linarith

end BoundaryFrame

end Matheron.Surface
