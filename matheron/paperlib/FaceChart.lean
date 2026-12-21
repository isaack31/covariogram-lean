import FaceChords
import TransformCoordinates
import Rays

/-! A coordinate change along an arbitrary real linear functional.
The two faces are measured in the same chart. -/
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

/-- Make the height the first coordinate, keeping the transverse
functional independent of the height variable. -/
theorem adapted (l r : Form) {a : E} (ha : l a = 1) (ra : r a = 0) :
    ∃ (e : Frame) (g : Y →ₗ[ℝ] ℝ), (∀ z, (e z).1 = l z) ∧ ∀ z, g (e z).2 = r z := by
  let W := LinearMap.ker l
  have sur : Function.Surjective l := by
    intro t
    exact ⟨t • a,by rw [map_smul,ha,smul_eq_mul,mul_one]⟩
  have dim : finrank ℝ W = 5 := by
    have d := l.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_self,finrank_euclideanSpace_fin] at d
    unfold W
    omega
  let f : W ≃ₗ[ℝ] Y := LinearEquiv.ofFinrankEq _ _ (by simpa using dim)
  let m := (LinearMap.id : E →ₗ[ℝ] E) - l.smulRight a
  let p := m.codRestrict W (fun z => by
    change l (z - l z • a) = 0
    rw [map_sub,map_smul,ha,smul_eq_mul,mul_one,sub_self])
  let T := l.prod (f.toLinearMap.comp p)
  have inj : Function.Injective T := by
    intro x y eq
    have z : T (x-y) = 0 := by rw [map_sub,eq,sub_self]
    change (l (x-y),f (p (x-y))) = ((0:ℝ),(0:Y)) at z
    obtain ⟨fst,snd⟩ := Prod.mk.inj z
    have h := congrArg Subtype.val (f.map_eq_zero_iff.mp snd)
    change x-y - l (x-y) • a = 0 at h
    rwa [fst,zero_smul,sub_zero,sub_eq_zero] at h
  let e := LinearEquiv.ofInjectiveOfFinrankEq T inj (by simp [finrank_prod])
  let g := r.comp (W.subtype.comp f.symm.toLinearMap)
  refine ⟨e.toContinuousLinearEquiv,g,fun _ => rfl,fun x => ?_⟩
  change r (f.symm (f (p x))) = r x
  rw [f.symm_apply_apply]
  change r (x - l x • a) = r x
  rw [map_sub,map_smul,ra,smul_zero,sub_zero]

def weight (g : Y →ₗ[ℝ] ℝ) (t : ℝ) (y : Y) := Real.exp (t * g y)

theorem no_high_zeros (hK : Body K) (e : Frame) (axis : ∀ x, (e x).1 = ⟪u,x⟫)
    (g : Y →ₗ[ℝ] ℝ) (tilt : ∀ x, g (e x).2 = ⟪v,x⟫) (t : ℝ)
    {m H : ℝ} (lo : ∃ p ∈ K, (e p).1 = m) (hi : ∃ p ∈ K, (e p).1 = H)
    (bound : ∀ z ∈ K, (e z).1 ∈ Icc m H)
    (large : mass (weight g t) {y | (m,y) ∈ e '' K} < mass (weight g t) {y | (H,y) ∈ e '' K})
    {z : ℕ → ℂ} (hz : ∀ j, 0 ≤ (z j).re)
    (freq : Tendsto (fun j => ‖z j‖) atTop atTop)
    (zeros : ∀ j, exponentialTransform K (Liu.axis (t • v) + z j • Liu.axis u) = 0) : False := by
  obtain ⟨k,reg⟩ := regular_subseq hz freq
  have pt (s : ℝ) (p : ∃ a ∈ K, (e a).1 = s) : ∃ y, (s,y) ∈ e '' K := by
    obtain ⟨a,ha,rfl⟩ := p
    exact ⟨_,a,ha,rfl⟩
  have cw : Continuous (weight g t) :=
    (continuous_const.mul g.continuous_of_finiteDimensional).rexp
  apply large.not_ge
  refine compare_faces (hK.compact.image e.continuous)
    (hK.convex.linear_image e.toLinearEquiv.toLinearMap) (pt _ lo) (pt _ hi) ?_ cw
      (fun _ => (Real.exp_pos _).le) reg ?_
  · rintro s y ⟨a,ha,h⟩
    exact (show (e a).1 = s from congrArg Prod.fst h) ▸ bound a ha
  let : (volume : Measure (ℝ × Y)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨c,nz,lap⟩ := Fibre.linear_laplace e
  intro j
  let d := g.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ Y)
  let f := (t:ℂ) • Complex.ofRealCLM.comp d +
    z (k j) • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ Y)
  have eq : Liu.axis (t • v) + z (k j) • Liu.axis u = f.comp e.toContinuousLinearMap := by
    ext1 x
    change (⟪t • v,x⟫:ℂ) + z (k j) * (⟪u,x⟫:ℂ) =
      (t:ℂ) * (g (e x).2:ℂ) + z (k j) * ((e x).1:ℂ)
    rw [axis,tilt,real_inner_smul_left,Complex.ofReal_mul]
  have zero := zeros (k j)
  rw [eq,lap hK.compact f] at zero
  refine Eq.trans ?_ ((mul_eq_zero.mp zero).resolve_left nz)
  unfold Fibre.laplace
  apply integral_congr_ae
  filter_upwards with a
  change (Real.exp (t*g a.2) : ℂ) * Complex.exp (z (k j) * (a.1 : ℂ)) =
    Complex.exp ((t:ℂ) * (g a.2:ℂ) + z (k j) * (a.1:ℂ))
  rw [Complex.exp_add,Complex.ofReal_exp,Complex.ofReal_mul]

end Matheron.Contact.Facet
