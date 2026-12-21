import ScaleLift
import SelectedSweeps

/-! Move the local scale criterion to either side of the same
factorization. Reflection swaps the factors and their normalizations. -/
open Set Filter Module Matheron.Boundary Matheron.Liu Matheron.Contact Matheron.Mean
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E₆ →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)

variable {K L P Q : Set E₆} {p q : E₆} {f g : V → ℂ}

theorem reverse_areas (areas : ContactAreas K P Q) : ContactAreas K Q P := by
  intro W same a b ka kb x hx y hy cx dx
  rw [add_comm]
  rw [add_comm x y] at cx dx
  exact areas W (same.trans (inf_comm _ _)) b a kb ka y hy x hx dx cx

theorem paired_of_local (hK : Body K) (hL : Body L) (fac : Factorization K L f g)
    (split : PlaneOverlap K L P Q) (fail : ¬ Splits (K-K))
    (uf : UniformExpansion (recentered f p) {i | ∀ z ∈ directions P, i z = 0})
    (ug : UniformExpansion (recentered g q) {i | ∀ z ∈ directions Q, i z = 0})
    (areas : ContactAreas K P Q) (loc : LocalScales P Q ∨ LocalScales Q P) :
    PairedMinima P Q := by
  obtain ⟨sp,dp,dq,dim,_⟩ := split
  rcases loc with ⟨e,e',T,ka,kb,a,sizes⟩|⟨e,e',T,ka,kb,a,sizes⟩
  · obtain ⟨U,b⟩ := paired_of_countable_scales hK hL fac sp.sum
      sp.right.1 sp.right.2.1 sp.left.1 sp.left.2.1 dp
      (by rw [commonPlane,inf_comm]; exact dim) uf ug areas fail ka kb a sizes
    exact ⟨e,e',_,U,ka,kb,a,b⟩
  have rev := fac.exchange hL
  obtain ⟨U,b⟩ := paired_of_countable_scales hK (reflected_body hL) rev
    (sp.sum.trans (add_comm _ _)) sp.left.1 sp.left.2.1 sp.right.1 sp.right.2.1 dq dim
    (rescale_expansion ug rev.analyticA) (rescale_expansion uf rev.analyticB)
    (reverse_areas areas) fail ka kb a sizes
  exact ⟨e',e,U,_,kb,ka,b,a⟩

end Matheron.DoubleTilt
