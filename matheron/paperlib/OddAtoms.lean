import Minkowski
import SummandRank
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! If the positive excess has no nonatomic contribution, every odd
test detecting asymmetry does so at an atom. This also works for an
infinite countable family of sides. -/
open Set MeasureTheory Filter Metric Matheron.Surface
open scoped ENNReal Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
variable {D : Set X}

/-- A positive excess on a measurable set of unit normals, with the
atoms of both orientations removed. -/
def DiffuseExcess (μ : Measure X) : Prop :=
  ∃ S : Set X, MeasurableSet S ∧ S ⊆ sphere (0:X) 1 ∧
    (∀ x ∈ S, μ {x} = 0 ∧ μ {-x} = 0) ∧ μ (-S) < μ S

variable {μ : Measure X} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private theorem symm_off (no : ¬ DiffuseExcess μ) {T : Set X}
    (m : MeasurableSet T) (sub : T ⊆ sphere (0:X) 1)
    (a : ∀ x ∈ T, μ {x} = 0 ∧ μ {-x} = 0) : μ T = μ (-T) := by
  apply le_antisymm (not_lt.mp (fun h => no ⟨T,m,sub,a,h⟩))
  by_contra! h
  refine no ⟨-T,m.neg,?_,?_,by rwa [neg_neg]⟩
  · intro x hx
    simpa [mem_sphere_zero_iff_norm] using sub (show -x ∈ T from hx)
  intro x hx
  obtain ⟨l,r⟩ := a (-x) hx
  exact ⟨by rwa [neg_neg] at r,l⟩

private theorem odd_atom (no : ¬ DiffuseExcess μ)
    {f : C(X,ℝ)} (bad : areaTest μ f ≠ areaTest μ (reflect f)) :
    ∃ n : X, ‖n‖ = 1 ∧ μ {n} ≠ μ {-n} ∧ f n ≠ f (-n) := by
  by_contra none
  let ν := μ.map (Neg.neg : X → X)
  let g := f - reflect f
  let Z := sphere (0:X) 1 ∩ {x | g x ≠ 0}
  have odd (x : X) : g (-x) = -g x := by simp [g,neg_sub]
  have mz : MeasurableSet Z := isClosed_sphere.measurableSet.inter
    (isOpen_ne_fun g.continuous continuous_const).measurableSet
  have inv : (Neg.neg : X → X) ⁻¹' Z = Z := by
    ext x
    simp [Z,odd]
  have atom (x : X) (hx : x ∈ Z) : μ {x} = μ {-x} := by
    by_contra ne
    exact none ⟨x,mem_sphere_zero_iff_norm.mp hx.1,ne,fun h => hx.2 (sub_eq_zero.mpr h)⟩
  let C := {x : X | 0 < μ {x}}
  have count : C.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := fun x => {x})
      measurableSet_singleton (fun _ _ h => Set.disjoint_singleton.mpr h)
  have eq : μ.restrict Z = ν.restrict Z := by
    ext s hs
    rw [Measure.restrict_apply hs,Measure.restrict_apply hs]
    let T := s ∩ Z
    have mt : MeasurableSet T := hs.inter mz
    have ct : (T ∩ C).Countable := count.mono inter_subset_right
    have split (m : Measure X) : m (T ∩ C) = ∑' x : ↥(T ∩ C), m {(x:X)} := by
      simpa only [preimage_id] using (tsum_measure_preimage_singleton (μ := m)
        (f := id) ct (fun x _ => measurableSet_singleton x)).symm
    change μ T = ν T
    rw [← measure_inter_add_sdiff (μ := μ) T count.measurableSet,
      ← measure_inter_add_sdiff (μ := ν) T count.measurableSet,split μ,split ν]
    refine congrArg₂ (· + ·) (tsum_congr fun x => ?_) ?_
    · have pre : (Neg.neg : X → X) ⁻¹' {(x:X)} = {-(x:X)} := by
        ext y
        exact neg_eq_iff_eq_neg
      unfold ν
      rw [Measure.map_apply continuous_neg.measurable (measurableSet_singleton _),pre]
      exact atom x x.2.1.2
    have mc : MeasurableSet (T \ C) := mt.inter count.measurableSet.compl
    unfold ν
    rw [Measure.map_apply continuous_neg.measurable mc]
    apply symm_off no mc (fun _ h => h.1.2.1)
    intro x hx
    have z := nonpos_iff_eq_zero.mp (not_lt.mp (show ¬ 0 < μ {x} from hx.2))
    exact ⟨z,(atom x hx.1.2).symm.trans z⟩
  have neg : (∫ x in Z, g x ∂μ) = -(∫ x in Z, g x ∂μ) := by
    calc
      _ = ∫ x in Z, g x ∂ν := congrArg (fun m : Measure X => ∫ x, g x ∂m) eq
      _ = ∫ x in (Neg.neg : X → X) ⁻¹' Z, g (-x) ∂μ :=
        setIntegral_map mz g.continuous.aestronglyMeasurable continuous_neg.aemeasurable
      _ = _ := by simp only [inv,odd,integral_neg]
  apply bad
  apply sub_eq_zero.mp
  rw [← map_sub]
  change (∫ x in sphere (0:X) 1, g x ∂μ) = 0
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := fun x => g x)
    isClosed_sphere.measurableSet (show Z ⊆ sphere (0:X) 1 from inter_subset_left)
    (fun x hx => not_ne_iff.mp fun h => hx.2 ⟨hx.1,h⟩)]
  linarith

theorem two_atoms (hD : Body D) (bad : ¬ HasCentre D)
    (no : ¬ DiffuseExcess (surface (body hD))) :
    ∃ u v : X, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ v ≠ u ∧ v ≠ -u ∧
      surface (body hD) {u} ≠ surface (body hD) {-u} ∧
      surface (body hD) {v} ≠ surface (body hD) {-v} := by
  have at_center (c : X) := odd_atom no
    (strict_reflection (by decide : 2 ≤ 2) hD hD rfl bad c).ne
  obtain ⟨u,hu,au,_⟩ := at_center 0
  let c := ((supportValue D 0 u - supportValue D 0 (-u))/2) • u
  have e : hD.support c u = hD.support c (-u) := by
    change supportValue D c u = supportValue D c (-u)
    rw [hD.support_recenter c u,hD.support_recenter c (-u),inner_neg_left]
    unfold c
    rw [
      real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
    ring
  obtain ⟨v,hv,av,ne⟩ := at_center c
  exact ⟨u,v,hu,hv,fun h => ne (by rw [h,e]),fun h => ne (by rw [h,neg_neg,e]),au,av⟩

end Matheron.Contact.Facet
