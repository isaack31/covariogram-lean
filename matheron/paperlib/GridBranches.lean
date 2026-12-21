import BranchChoice

/-! Spectral data on a nonpolygonal sum in the physical grid.
The centred sum indexes the roots. Each individual mean retains
the translation of its own section. -/
open Set MeasureTheory Filter ConvexBody Matheron.Boundary Matheron.Liu
  Matheron.Mean Matheron.Spectrum Matheron.FourRays
open scoped Real RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)
variable {φ : E ≃L[ℝ] Coords} {K L : Set E} {p q : E}
    {f g : V → ℂ} {m : ℕ → ℕ} {I J : Set (X × X)} {C : Family I} {D : Family J}

structure BranchData (m : ℕ → ℕ) (A B : Figure) (a b : X) where
  F : X → ℂ → ℂ
  G : X → ℂ → ℂ
  left : RayFamily m ((A : Set X) + {a}) F
  right : RayFamily m ((B : Set X) + {b}) G
  product : ∀ w z, F w z * G w z / (F w 0 * G w 0) =
    Liu.ray ((A : Set X) + {a} + ((B : Set X) + {b})) (axis w) z
  law : RadialLaw (A+B)
  choice : Assigned law F G
  simple : ∀ n w, w ≠ 0 →
    BandRoot (fun t => Fibre.laplace ((A+B : Figure) : Set X) (Spectrum.frequency w t))
      ((A+B).innerSupportFun w) n (law.r n w)

theorem RayGrid.branches (h : RayGrid K f g p q m φ C D) (hK : Body K)
    (fac : Factorization K L f g) (grid : CentredGrid C D)
    (i : C.idx) (j : D.idx) (bad : ¬ FiniteHull (C.sets i + D.sets j)) :
    Nonempty (BranchData m (C.shape i) (D.shape j) (C.shift i) (D.shift j)) := by
  obtain ⟨_,_,_,_,rays⟩ := h
  obtain ⟨F,G,af,ag,prod⟩ := (rays i j).families hK fac
  have np : Nonpolygon (C.shape i + D.shape j) :=
    ⟨grid.body i j,CentredGrid.symmetry C D i j,bad⟩
  have eq : C.sets i + {C.shift i} + (D.sets j + {D.shift j}) =
      ((C.shape i + D.shape j : Figure) : Set X) + {C.shift i + D.shift j} := by
    unfold Family.sets
    rw [coe_add,add_add_add_comm,singleton_add_singleton]
  obtain ⟨R,ch,sl⟩ := assign_branches np eq af ag prod
  exact ⟨⟨F,G,af,ag,prod,R,ch,sl⟩⟩

end Matheron.DoubleTilt
