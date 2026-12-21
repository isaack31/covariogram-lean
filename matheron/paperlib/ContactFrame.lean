import DenseTemplates
import SixFrontier
import Mathlib.Tactic.FinCases

/-! A rank-four summand determines real coordinates and a complex
slope chart. Dense inclusions and uncountably many exact copies have
different roles in the contact argument. -/
open Set Module MeasureTheory Matheron.Contact Matheron.Boundary
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron.Liu

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

variable {K : Set E}

theorem quotient_frame {G Z : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (W : Submodule ℝ G) (d : finrank ℝ W = finrank ℝ Z)
    (dim : finrank ℝ G = 2 + finrank ℝ Z) :
    ∃ e : G ≃L[ℝ] (X × Z), ∀ x : G, (e x).1 = 0 ↔ x ∈ W := by
  have j := W.finrank_quotient_add_finrank
  rw [d,dim] at j
  let f : (G ⧸ W) ≃ₗ[ℝ] X :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin]; omega)
  let p := f.toLinearMap.comp W.mkQ
  have kp (x : G) : p x = 0 ↔ x ∈ W :=
    f.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero _)
  obtain ⟨U,hu⟩ := W.exists_isCompl
  let w : W ≃ₗ[ℝ] Z := LinearEquiv.ofFinrankEq _ _ d
  let z := w.toLinearMap.comp (W.projectionOnto U hu)
  have inj : Function.Injective (p.prod z) := by
    intro x y he
    rw [← sub_eq_zero,← map_sub] at he
    change (p (x-y),z (x-y)) = ((0:X),(0:Z)) at he
    obtain ⟨l,r⟩ := Prod.mk.inj he
    let v : W := ⟨x-y,(kp _).mp l⟩
    change w (W.projectionOnto U hu (v : G)) = 0 at r
    rw [Submodule.projectionOnto_apply_left,w.map_eq_zero_iff] at r
    exact sub_eq_zero.mp (congrArg Subtype.val r)
  let e := LinearEquiv.ofInjectiveOfFinrankEq (p.prod z) inj (by rw [finrank_prod,dim,finrank_euclideanSpace_fin])
  exact ⟨e.toContinuousLinearEquiv,kp⟩

theorem rank_frame {A : Set E} (d : finrank ℝ (directions A) = 4) :
    ∃ e : Frame, ∀ x : E, (e x).1 = 0 ↔ x ∈ directions A := by
  exact quotient_frame (directions A) (by simpa using d) (by simp)

def unit2 (j : Fin 2) : X := EuclideanSpace.single j 1

theorem frame_chart (e : Frame) {W : Submodule ℝ E}
    (ker : ∀ x : E, (e x).1 = 0 ↔ x ∈ W) :
    ∃ L : SlopeChart ({i : V | ∀ z ∈ W, i z = 0}), ∀ r : ℝ,
      L.dir r = baseAxis e (unit2 0 + r • unit2 1) := by
  let A (j : Fin 2) := baseAxis e (unit2 j)
  have ev (j : Fin 2) (x : E) : A j x = ((e x).1 j : ℂ) := by
    change (⟪unit2 j,(e x).1⟫ : ℂ) = _
    simp [unit2]
  have span (i : V) (hi : i ∈ {i : V | ∀ z ∈ W, i z = 0}) : ∃ s t : ℂ, i = s • A 0 + t • A 1 := by
    let v (j : Fin 2) := e.symm (unit2 j,0)
    refine ⟨i (v 0),i (v 1),?_⟩
    ext1 x
    let y := (e x).1
    have split : y = y 0 • unit2 0 + y 1 • unit2 1 := by
      ext j; fin_cases j <;> simp [unit2]
    have mem : x - (y 0 • v 0 + y 1 • v 1) ∈ W := by
      apply (ker _).mp
      rw [map_sub,map_add,map_smul,map_smul]
      simp only [v,e.apply_symm_apply]
      exact sub_eq_zero.mpr split
    have z := hi _ mem
    rw [map_sub,sub_eq_zero,map_add,map_smul,map_smul] at z
    change i x = i (v 0) * A 0 x + i (v 1) * A 1 x
    rw [z,ev,ev,Complex.real_smul,Complex.real_smul]
    unfold y; ring
  refine ⟨⟨A 0,A 1,?_,?_,span⟩,?_⟩
  · intro t x hx
    change A 0 x + t * A 1 x = 0
    simp [ev,(ker x).mpr hx]
  · intro t x hx
    change t * A 1 x = 0
    simp [ev,(ker x).mpr hx]
  · intro t
    ext1 x
    change (⟪unit2 0,(e x).1⟫ : ℂ) + (t : ℂ) * (⟪unit2 1,(e x).1⟫ : ℂ) =
      (⟪unit2 0 + t • unit2 1,(e x).1⟫ : ℂ)
    rw [inner_add_left,real_inner_smul_left,Complex.ofReal_add,Complex.ofReal_mul]

def ExposedCopies (J : Set (X × Y)) (T : Set Y) : Prop :=
  ¬ Set.Countable {r : ℝ | ∃ (x : X) (s : Y), x ∈ Prod.fst '' J ∧
    (∀ y ∈ Prod.fst '' J, ⟪unit2 0 + r • unit2 1,y⟫ =
      supportValue (Prod.fst '' J) 0 (unit2 0 + r • unit2 1) → y = x) ∧
    sec4 J x = (fun t => t-s) '' T}

theorem minimum_of_hits {a : C(E,ℝ)} (hK : Body K) (e : Frame)
    (ker : ∀ x : E, (e x).1 = 0 ↔ x ∈ directions (summand a))
    {T : Set Y} (hT : Body T) (hit : TemplateHits (e '' K) T)
    (many : ExposedCopies (e '' K) T) : MinimumContacts K (horizontal a) := by
  obtain ⟨L,eq⟩ := frame_chart e ker
  unfold ExposedCopies at many
  generalize hs : {r : ℝ | _} = S at many
  refine ⟨e,T,L,Complex.ofReal '' S,hT,?_,?_⟩
  · intro h
    exact many (Set.MapsTo.countable_of_injOn (f := Complex.ofReal) (s := S) (t := Complex.ofReal '' S)
      (fun r hr => ⟨r,hr,rfl⟩) Complex.ofReal_injective.injOn h)
  · rintro _ ⟨r,hr,rfl⟩
    rw [← hs] at hr
    obtain ⟨x,s,hx,face,copy⟩ := hr
    exact ⟨_,x,s,eq r,hx,face,hit.minimum (hK.compact.image e.continuous)
      (hK.convex.linear_image e.toLinearEquiv.toLinearMap)
      (hT.full.mono interior_subset) copy,copy⟩

end Matheron.Liu
