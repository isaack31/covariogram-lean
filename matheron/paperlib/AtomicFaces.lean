import OddAtoms
import ReverseNormals
import FaceAxes

/-! In dimension two an atom of surface area measure is the length
of the supporting segment. Equal transverse spans would identify
opposite segments by a point reflection, preserving that length. -/
open TauCeti Module Matheron.Fibre.Modes Matheron.Fibre.Modes.Horizontal
open Set MeasureTheory Filter Metric Matheron.Surface
open scoped ENNReal Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
variable {D : Set X}

variable {u v : X} {e : X ≃ₗ[ℝ] Base}

theorem length_atom (hD : Body D) (hu : ‖u‖ = 1) :
    surface (body hD) {u} = μH[1] (normalPatch D {u}) := by
  have m : MeasurableSet (normalPatch D {u}) := by
    have eq : normalPatch D {u} = D ∩ {p | ∀ y ∈ D, ⟪u,y⟫ ≤ ⟪u,p⟫} := by
      ext p
      simp [normalPatch,hu]
    rw [eq]
    apply IsClosed.measurableSet
    refine hD.compact.isClosed.inter ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.inner continuous_id)
  have h := surface_measurable_patch (by decide : 2 ≤ 2) hD (measurableSet_singleton u) m
  change surface (body hD) {u} = μHE[1] (normalPatch D {u}) at h
  rwa [Measure.euclideanHausdorffMeasure_one] at h

private def normalForm (e : X ≃ₗ[ℝ] Base) (u : X) : RealTest :=
  ((innerSL ℝ u).toLinearMap.comp e.symm.toLinearMap).toContinuousLinearMap

private theorem form_image (e : X ≃ₗ[ℝ] Base) (hu : ‖u‖ = 1) (x : X) :
    e x ∈ contacts (e '' D) (normalForm e u) ↔ x ∈ normalPatch D {u} := by
  have ev (a : X) : normalForm e u (e a) = ⟪u,a⟫ := by
    change ⟪u,e.symm (e a)⟫ = _
    rw [e.symm_apply_apply]
  simp [contacts,normalPatch,hu,ev]

private theorem span_ne (hD : Body D) (hu : ‖u‖ = 1)
    (bad : surface (body hD) {u} ≠ surface (body hD) {-u}) {τ : RealTest}
    (axes : ∀ a b, normalForm e u a = normalForm e u b → τ a = τ b → a = b) :
    faceSpan (e '' D) (normalForm e u) τ ≠ faceSpan (e '' D) (-normalForm e u) τ := by
  intro eq
  have neg : normalForm e (-u) = -normalForm e u := by
    apply ContinuousLinearMap.ext
    intro x
    change ⟪-u,e.symm x⟫ = -⟪u,e.symm x⟫
    rw [inner_neg_left]
  have hv : ‖-u‖ = 1 := by rwa [norm_neg]
  obtain ⟨s,pair⟩ := faces_of_eq_span (hD.compact.image e.continuous_of_finiteDimensional)
    (hD.convex.linear_image e.toLinearMap) ((hD.full.mono interior_subset).image e) axes eq
  have pre : normalPatch D {u} =
      (IsometryEquiv.subLeft (e.symm s)) ⁻¹' normalPatch D {-u} := by
    ext x
    change x ∈ normalPatch D {u} ↔ e.symm s - x ∈ normalPatch D {-u}
    rw [← form_image e hu,← form_image e hv,map_sub,e.apply_symm_apply,neg]
    exact pair (e x)
  apply bad
  rw [length_atom hD hu,length_atom hD hv,pre,IsometryEquiv.hausdorffMeasure_preimage]

private theorem independent_forms (e : X ≃ₗ[ℝ] Base) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ne : v ≠ u) (neg : v ≠ -u) (a b : Base)
    (p : normalForm e u a = normalForm e u b) (q : normalForm e v a = normalForm e v b) :
    a = b := by
  by_contra hab
  let w := e.symm a - e.symm b
  have hw : w ≠ 0 := sub_ne_zero.mpr (e.symm.injective.ne hab)
  let W := (Submodule.span ℝ ({w} : Set X))ᗮ
  have dim : finrank ℝ W = 1 := by
    have d := (Submodule.span ℝ ({w} : Set X)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hw,finrank_euclideanSpace_fin] at d
    unfold W
    omega
  have mem (x : X) (h : normalForm e x a = normalForm e x b) : x ∈ W := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [real_inner_comm,show w = e.symm a - e.symm b from rfl,inner_sub_right]
    exact sub_eq_zero.mpr h
  have nz : (⟨u,mem u p⟩ : W) ≠ 0 := by
    intro h
    have z : u = 0 := congrArg Subtype.val h
    simp [z] at hu
  obtain ⟨t,ht⟩ := exists_smul_eq_of_finrank_eq_one dim nz (⟨v,mem v q⟩ : W)
  have h : t • u = v := congrArg Subtype.val ht
  have a : |t| = 1 := by
    rw [← h,norm_smul,Real.norm_eq_abs,hu,mul_one] at hv
    exact hv
  rcases (abs_eq zero_le_one).mp a with rfl | rfl
  · exact ne (by simpa using h.symm)
  exact neg (by simpa using h.symm)

theorem two_spans (hD : Body D) (bad : ¬ HasCentre D)
    (no : ¬ DiffuseExcess (surface (body hD))) (e : X ≃ₗ[ℝ] Base) :
    ∃ n m : RealTest, (∀ a b, n a = n b → m a = m b → a = b) ∧
      faceSpan (e '' D) n m ≠ faceSpan (e '' D) (-n) m ∧
      faceSpan (e '' D) m n ≠ faceSpan (e '' D) (-m) n := by
  obtain ⟨u,v,hu,hv,ne,neg,l,r⟩ := two_atoms hD bad no
  have axes := independent_forms e hu hv ne neg
  exact ⟨_,_,axes,span_ne hD hu l axes,span_ne hD hv r (fun x y i j => axes x y j i)⟩

end Matheron.Contact.Facet
