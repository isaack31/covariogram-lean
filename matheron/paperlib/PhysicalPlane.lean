import ContactRowZero
import RodLeading

/-! The period and every polynomial row used below come from the
same pair of contacts. The imaginary part is fixed before the real
transverse tilt is chosen. -/
open Set Filter MeasureTheory Matheron.Contact Matheron.Liu Matheron.Boundary
  Matheron.Boundary.Endpoint Matheron.Mean
open scoped Topology Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "W" => (X₂ →L[ℝ] ℂ)
local notation "Coords" => ((X₂ × X₂) × X₂)
variable {φ : E ≃L[ℝ] Coords} {K L P Q : Set E} {p q : E}
    {f g : V → ℂ} {a b : BaseContact K} {d l : ℕ} {k : ℕ → ℕ}
    {I J : Set (X₂ × X₂)} {F : Family I} {G : Family J}

theorem PhysicalRays.period_rows (hK : Body K) (fac : Factorization K L f g)
    (hk : StrictMono k) (chart : Chart K I J φ (p+q)) (grid : CentredGrid F G)
    (i : F.idx) (j : G.idx) {u v : X₂} (ai : F.sets i = rod u) (bj : G.sets j = rod v)
    {c : BaseContact K} (mc : ∀ z, (c.frame z).1 = rowMap φ z)
    (loc : c.x - rowMap φ (p+q) = F.point i) (same : a.axis = c.axis)
    (col : b.axis = Liu.axis (second φ (normal j)))
    (rays : PhysicalRays K f g p q k φ a b
      (F.sets i + {F.shift i}) (G.sets j + {G.shift j})) :
    ∃ y : X₂, ∀ t : ℝ, let w := Endpoint.frequency (transverse u) y t
      w (u+u) ≠ 0 ∧ Complex.exp (w (u+u)) = 1 ∧
        RowZero (verticalSum J (F.sets i)) (normal j) w := by
  have body := grid.body i j
  rw [ai,bj] at body
  rw [bj] at rays
  obtain ⟨d,l,_,_,all⟩ := rays
  choose P Q rows other np nq prod means using all
  have rf : RayFamily k (F.sets i + {F.shift i}) (fun x z => (P x z).coeff d) := by
    obtain ⟨ap,cp,op⟩ := regular_coeff hK fac.analyticB fac.typeB rows d
    exact ⟨ap,cp,fun x => (rows x).analytic d,op,np,scale_coeff rows d,fun x c => (means x c).1⟩
  have rg : RayFamily k (rod v + {G.shift j}) (fun x z => (Q x z).coeff l) := by
    obtain ⟨aq,cq,oq⟩ := regular_coeff hK fac.analyticA fac.typeA other l
    exact ⟨aq,cq,fun x => (other x).analytic l,oq,nq,scale_coeff other l,fun x c => (means x c).2⟩
  obtain ⟨C,hol,line,identity⟩ := extend_coefficients hK fac rows
  have live : C d 0 ≠ 0 := by
    have e := line d 0 0
    rw [show (0:ℂ) • Liu.axis (0:X₂) = 0 from zero_smul ℂ (Liu.axis (0:X₂))] at e
    exact e.symm ▸ np 0
  obtain ⟨y,plane⟩ := rf.rod_plane (S := F.shape i) rg hk (F.symmetric i) ai body
    (hol d) (line d) prod
  refine ⟨y,?_⟩
  intro t w
  obtain ⟨nonzero,per,zero⟩ := plane t
  exact ⟨nonzero,per,row_zero_of_dual hK fac.analyticB chart i j mc loc same col
    hol identity live zero⟩

end Matheron.DoubleTilt
