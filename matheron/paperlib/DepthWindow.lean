import DepthEnergy
import DepthSupport
import PhysicalExit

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

open Convex TauCeti
variable {hK : Body K}
namespace BoundaryFrame
variable (B : BoundaryFrame hK)

def band (v : V) := {z : S × ℝ | z.2 < |⟪B.dir z.1,v⟫|}

theorem band_meas (v : V) : MeasurableSet (B.band v) :=
  measurableSet_lt measurable_snd
    ((show Continuous (fun w : V => |⟪w,v⟫|) by fun_prop).measurable.comp
      (B.measurable_dir.comp measurable_fst))

theorem band_lt {v : V} {z : S × ℝ} (h : z ∈ B.band v) : z.2 < ‖v‖ := by
  have b := abs_real_inner_le_norm (B.dir z.1) v
  rw [B.dir_unit,one_mul] at b
  exact lt_of_lt_of_le h b

def windowMass (v : V) (t : ℝ) (f : V → ℝ) :=
  ∫ z in B.band v, B.sample t f z ∂B.depths

theorem band_integral {v : V} {T : ℝ} (hT : ‖v‖ ≤ T) (g : S × ℝ → ℝ) :
    (∫ z in B.band v, g z ∂B.depths) =
      ∫ z, (B.band v).indicator g z ∂B.law.prod (volume.restrict (Ioo 0 T)) := by
  rw [← B.depth_restrict, setIntegral_indicator (B.band_meas v),
    inter_eq_self_of_subset_right (fun _ hz => (B.band_lt hz).trans_le hT)]

private theorem exit_decompose {v : V} {t T : ℝ} (hn : 1 ≤ n) (ht : 0 < t)
    (hT : ‖v‖ < T)
    (off : ∀ z : S × ℝ, T ≤ z.2 → B.weight t z ≠ 0 →
      Exit.test K (t • v) (B.depthPoint t z) = 0)
    {f : V → ℝ} (m : Measurable f) (lp : MemLp f 2 (volume.restrict K))
    (l : MemLp (B.sample t f) 2 (B.law.prod (volume.restrict (Ioo 0 T)))) :
    exits K (t • v) f / t - B.windowMass v t f =
      ∫ z, B.discrepancy B.ray v t z * B.sample t f z
        ∂B.law.prod (volume.restrict (Ioo 0 T)) := by
  let μ := B.law.prod (volume.restrict (Ioo 0 T))
  let D := fun z => B.discrepancy B.ray v t z * B.sample t f z
  let G := fun z => B.weight t z * (Exit.test K (t • v) (B.depthPoint t z) * f (B.depthPoint t z))
  have gd : MemLp (B.discrepancy B.ray v t) 2 μ :=
    MemLp.of_bound (B.discrepancy_meas B.ray_meas v t).aestronglyMeasurable 3
      (.of_forall fun z => B.discrepancy_bound _ _ _ z)
  have cut : {z : S × ℝ | z.2 < T}.indicator G = G := by
    funext z
    by_cases h : z.2 < T
    · exact indicator_of_mem h _
    rw [indicator_of_notMem h]
    by_cases hw : B.weight t z = 0
    · simp [G,hw]
    simp [G,off z (le_of_not_gt h) hw]
  have sum : G = D + (B.band v).indicator (B.sample t f) := by
    funext z
    simp only [G,D,Pi.add_apply,discrepancy,depthPoint,sample,band,indicator,mem_ofPred_eq]
    split <;> ring
  rw [exits_eq hK _ lp,B.depth_integral hn ht
    (f := fun x => Exit.test K (t • v) x * f x) ((measurable_exit hK _).mul m),
    mul_div_cancel_left₀ _ ht.ne',windowMass,B.band_integral hT.le]
  change (∫ z, G z ∂B.depths) - _ = ∫ z, D z ∂μ
  rw [← cut,integral_indicator (measurableSet_lt measurable_snd measurable_const),
    B.depth_restrict,sum]
  simp only [Pi.add_apply]
  rw [integral_add (show Integrable D μ from gd.integrable_mul l)
      ((l.integrable (by norm_num)).indicator (B.band_meas v)),add_sub_cancel_right]

/-- Shell growth and almost-everywhere regularity suffice for the
moving-field approximation. The conclusion compares actual volume
integrals on K to weighted samples in a fixed normal window. -/
theorem exit_error (hn : 1 ≤ n) (v : V) {f : V → ℝ}
    (m : Measurable f) (lp : MemLp f 2 (volume.restrict K)) {C : ℝ} (hc : 0 ≤ C)
    (e : ∀ r : ℝ, 0 < r → (∫ x in Caps.shell hK r, f x ^ 2) ≤ C*r) :
    Tendsto (fun t : ℝ => exits K (t • v) f / t - B.windowMass v t f)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨T,hT,off⟩ := B.exit_support v
  have p := (norm_nonneg v).trans_lt hT
  have h (t : ℝ) (ht : 0 < t) := B.slab_energy hn ht p m lp hc (e _ (mul_pos ht p))
  refine (B.window_pairing B.ray_meas B.ray_normal v T (fun t => B.sample t f)
    (C := C*T) (eventually_mem_nhdsWithin.mono h)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (B.exit_decompose hn ht hT (off t ht) m lp (h t ht).1).symm

end BoundaryFrame

end Matheron.Surface
