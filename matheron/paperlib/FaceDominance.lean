import FaceChart
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! A real tilt separates faces whenever one extends strictly farther
in the transverse direction. -/
open Set MeasureTheory Filter
open scoped ENNReal Pointwise Topology
noncomputable section
namespace Matheron.Contact.Facet
local notation "Y" => EuclideanSpace ℝ (Fin 5)
open Module Matheron.Liu
open scoped RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Frame" => (E ≃L[ℝ] (ℝ × Y))
local notation "Form" => (E →ₗ[ℝ] ℝ)
variable {l r : Form} {e : Frame} {K L P Q : Set E} {x y p u v : E}

theorem dominates {A B : Set Y} (hA : Body A) (kB : IsCompact B) (nB : B.Nonempty)
    {w : Y} (hw : w ∈ A) (g : Y →ₗ[ℝ] ℝ) (gt : ∀ a ∈ B, g a < g w) :
    ∀ᶠ t : ℝ in atTop, mass (weight g t) B < mass (weight g t) A := by
  have cg := g.continuous_of_finiteDimensional
  obtain ⟨b,hb,hmax⟩ := kB.exists_isMaxOn nB cg.continuousOn
  obtain ⟨c,bc,cw⟩ := exists_between (gt b hb)
  let U := {a | c < g a} ∩ interior A
  have op : IsOpen U := (isOpen_lt continuous_const cg).inter isOpen_interior
  have sub : U ⊆ A := inter_subset_right.trans interior_subset
  have ne : U.Nonempty := by
    have mem : w ∈ closure (interior A) := by
      rw [hA.convex.closure_interior_eq_closure_of_nonempty_interior hA.full]
      exact subset_closure hw
    exact mem_closure_iff.mp mem _ (isOpen_lt continuous_const cg) cw
  have uf : volume U < ∞ := (measure_mono sub).trans_lt hA.compact.measure_lt_top
  have up : 0 < volume.real U :=
    ENNReal.toReal_pos (op.measure_pos volume ne).ne' uf.ne
  have large : Tendsto (fun t : ℝ => Real.exp (t*(c-g b))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.mpr bc))
  filter_upwards [eventually_ge_atTop (0:ℝ),
    large.eventually (eventually_gt_atTop (volume.real B / volume.real U))] with t ht big
  have cw' : Continuous (weight g t) := (continuous_const.mul cg).rexp
  have iw : IntegrableOn (weight g t) A := cw'.continuousOn.integrableOn_compact hA.compact
  have comp : volume.real B * Real.exp (t*g b) < volume.real U * Real.exp (t*c) := by
    have h := (div_lt_iff₀ up).mp big
    rw [mul_sub, Real.exp_sub, div_mul_eq_mul_div,lt_div_iff₀ (Real.exp_pos _)] at h
    exact h.trans_eq (mul_comm _ _)
  unfold mass
  calc
    _ ≤ ∫ _ in B, Real.exp (t*g b) :=
      setIntegral_mono_on (cw'.continuousOn.integrableOn_compact kB)
        (integrableOn_const kB.measure_lt_top.ne) kB.measurableSet
        fun a ha => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmax ha) ht)
    _ < ∫ _ in U, Real.exp (t*c) := by
      rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]
      exact comp
    _ ≤ ∫ a in U, weight g t a :=
      setIntegral_mono_on (integrableOn_const uf.ne) (iw.mono_set sub) op.measurableSet
        fun a ha => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (show c < g a from ha.1).le ht)
    _ ≤ _ := setIntegral_mono_set iw (.of_forall fun _ => (Real.exp_pos _).le)
      (.of_forall fun _ h => sub h)

end Matheron.Contact.Facet
