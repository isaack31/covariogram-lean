import PolygonSide
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The quotient by the phase group records simultaneous congruences
at all vertices. An order-two exception forces integral coordinates. -/
open Set Module Matheron.Liu Matheron.FourRays
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt.Turn.MaxSide

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "P" => ℝ × ℝ
local notation "Form" => X →ₗ[ℝ] ℝ
variable {S V : Set X} {p q : X}


variable {u v r : X}

private def phases (V : Set X) : AddSubgroup X where
  carrier := vertexPhases V
  zero_mem' := by
    refine ⟨0,fun p _ => ⟨0,?_⟩⟩
    simp
  add_mem' := by
    rintro a b ⟨i,hi⟩ ⟨j,hj⟩
    refine ⟨i+j,fun p hp => ?_⟩
    obtain ⟨k,hk⟩ := hi p hp
    obtain ⟨l,hl⟩ := hj p hp
    refine ⟨k+l,?_⟩
    rw [inner_add_left,hk,hl]
    push_cast
    ring
  neg_mem' := by
    rintro a ⟨i,hi⟩
    refine ⟨-i,fun p hp => ?_⟩
    obtain ⟨k,hk⟩ := hi p hp
    refine ⟨-k,?_⟩
    rw [inner_neg_left,hk]
    push_cast
    ring

private theorem grid (sing : SingularPhases S u v)
    (hp : p ∈ S.extremePoints ℝ) (hq : q ∈ S.extremePoints ℝ)
    (up : ⟪u,p⟫ = 1) (vp : ⟪v,p⟫ = 1) (uq : ⟪u,q⟫ = -1) (vq : ⟪v,q⟫ = 1) :
    SingularGrid S u v (QuotientAddGroup.mk' (phases (S.extremePoints ℝ)) u)
      (QuotientAddGroup.mk' (phases (S.extremePoints ℝ)) v) := by
  let proj := QuotientAddGroup.mk' (phases (S.extremePoints ℝ))
  intro w z hit crit
  have locked := sing w z hit crit
  obtain ⟨j,vals⟩ := locked
  obtain ⟨k,pk⟩ := vals p hp
  obtain ⟨l,ql⟩ := vals q hq
  simp only [inner_add_left,real_inner_smul_left,up,vp,uq,vq] at pk ql
  have wi : w / Real.pi = ((k-l:ℤ):ℝ) := by push_cast; linarith
  have zj : z / Real.pi = ((j+k+l:ℤ):ℝ) := by push_cast; linarith
  refine ⟨k-l,j+k+l,(div_eq_iff Real.pi_pos.ne').mp wi,
    (div_eq_iff Real.pi_pos.ne').mp zj,?_⟩
  have mem := sing w z hit crit
  rw [wi,zj,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul] at mem
  change (k-l) • proj u + (j+k+l) • proj v = 0
  rw [← map_zsmul,← map_zsmul,← map_add]
  exact (QuotientAddGroup.eq_zero_iff (N := phases (S.extremePoints ℝ)) _).mpr mem

private theorem integral_of_double (hp : p ∈ V) (up : ⟪u,p⟫ = 1)
    (double : u+u ∈ vertexPhases V) :
    ∀ z ∈ V, ∃ i : ℤ, ⟪u,z⟫ = (i:ℝ) := by
  obtain ⟨j,val⟩ := double
  obtain ⟨k,hk⟩ := val p hp
  rw [inner_add_left,up] at hk
  intro z hz
  obtain ⟨l,hl⟩ := val z hz
  rw [inner_add_left] at hl
  refine ⟨1+l-k,?_⟩
  push_cast
  linarith

theorem phase_cases (sing : SingularPhases S u v)
    (hp : p ∈ S.extremePoints ℝ) (hq : q ∈ S.extremePoints ℝ)
    (hr : r ∈ S.extremePoints ℝ)
    (up : ⟪u,p⟫ = 1) (vp : ⟪v,p⟫ = 1) (uq : ⟪u,q⟫ = -1) (vq : ⟪v,q⟫ = 1)
    (lo : 1 < ⟪u,r⟫) (hi : ⟪u,r⟫ < 3) :
    RegularColumns S u v ∨ ∀ z ∈ S.extremePoints ℝ,
      ∃ i j : ℤ, ⟪u,z⟫ = (i:ℝ) ∧ ⟪v,z⟫ = (j:ℝ) := by
  let proj := QuotientAddGroup.mk' (phases (S.extremePoints ℝ))
  have ker (w : X) : proj w = 0 ↔ w ∈ vertexPhases (S.extremePoints ℝ) :=
    QuotientAddGroup.eq_zero_iff (N := phases (S.extremePoints ℝ)) w
  have nz : proj u ≠ 0 := by
    intro h
    obtain ⟨j,val⟩ := (ker u).mp h
    obtain ⟨k,hk⟩ := val p hp
    obtain ⟨l,hl⟩ := val r hr
    rw [up] at hk
    have pos : (0:ℝ) < ((l-k:ℤ):ℝ) := by push_cast; linarith
    have small : ((l-k:ℤ):ℝ) < 1 := by push_cast; linarith
    have a : (0:ℤ) < l-k := by exact_mod_cast pos
    have b : l-k < (1:ℤ) := by exact_mod_cast small
    omega
  by_cases good : proj u + proj u ≠ 0 ∨ proj v ≠ proj u
  · exact .inl ((grid sing hp hq up vp uq vq).regular_columns nz good)
  push Not at good
  have uu := (ker (u+u)).mp (by rw [map_add]; exact good.1)
  have vv := (ker (v+v)).mp (by rw [map_add,good.2]; exact good.1)
  right
  intro z hz
  obtain ⟨i,hi⟩ := integral_of_double hp up uu z hz
  obtain ⟨j,hj⟩ := integral_of_double hp vp vv z hz
  exact ⟨i,j,hi,hj⟩

end Matheron.DoubleTilt.Turn.MaxSide
