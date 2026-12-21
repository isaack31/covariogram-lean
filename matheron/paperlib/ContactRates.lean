import ContactMeans
import PositiveContacts

/-! The selected factors supply the rows, their degrees and the
nonvanishing at the origin. No additional growth hypothesis on a
section transform or on its factors is imposed. -/
open Set MeasureTheory Filter Polynomial Matheron.Contact Matheron.Liu
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {K L : Set E} {a b : BaseContact K} {P : ℂ → ℂ[X]}
    {f g Z : V → ℂ} {i j w : V} {p q x y : E} {d l : ℕ} {k : ℕ → ℕ} {r s : C(E,ℝ)}

private theorem at_origin (row : TiltRow K f g p q i j d l w Z P) :
    TiltRow K f g p q i j d l 0 Z (fun _ => P 0) := by
  have eq (z : ℂ) : z • (0:V) = (0:ℂ) • w := by
    ext1 u
    change z * (0:ℂ) = 0 * w u
    rw [mul_zero,zero_mul]
  refine ⟨fun _ => row.degree 0,fun _ => differentiable_const _,fun u z => ?_,fun u z => ?_⟩
  · simp only [eq]
    exact row.limit u 0
  · simp only [eq]
    exact row.product u 0

/-- Both horizontal orders are selected before the transverse vector.
The two limits are obtained from the same physical pair, for arbitrary
contacts satisfying the defining base and volume conditions. -/
theorem contact_rates (hK : Body K) (hL : Body L)
    (split : PlaneOverlap K L (summand r) (summand s))
    (rates : ∀ u, hK.support 0 u = r u + s u) (fac : Factorization K L f g)
    (hk : StrictMono k) (gf : AxisGrowth f k r) (gg : AxisGrowth g k s)
    (uf : UniformExpansion (recentered f p) {i | ∀ z ∈ directions (summand r), i z = 0})
    (ug : UniformExpansion (recentered g q) {i | ∀ z ∈ directions (summand s), i z = 0})
    (hx : x ∈ summand r) (hy : y ∈ summand s)
    (pa : ∀ z, (a.frame z).1 = 0 ↔ z ∈ directions (summand s))
    (pb : ∀ z, (b.frame z).1 = 0 ↔ z ∈ directions (summand r))
    (la : a.x = (a.frame (x+y)).1) (lb : b.x = (b.frame (x+y)).1) :
    ∃ d l : ℕ, Along (recentered f p) b.axis d ∧ Along (recentered g q) a.axis l ∧
      ∀ v : E, ∃ P Q : ℂ → ℂ[X],
        TiltRow K f g p q b.axis a.axis d l (Liu.axis v) (fibreRatio K a.frame a.x) P ∧
        TiltRow K g f q p a.axis b.axis l d (Liu.axis v) (fibreRatio K b.frame b.x) Q ∧
        (P 0).coeff d ≠ 0 ∧ (Q 0).coeff l ≠ 0 ∧
        Tendsto (rayMean k (fun t => (P t).coeff d)) atTop
          (𝓝 (sectionHeight (summand r) (summand s) x p v)) ∧
        Tendsto (rayMean k (fun t => (Q t).coeff l)) atTop
          (𝓝 (sectionHeight (summand s) (summand r) y q v)) := by
  obtain ⟨spl,dr,ds,dim,_⟩ := split
  obtain ⟨kr,vr,_⟩ := spl.left
  obtain ⟨ks,vs,_⟩ := spl.right
  have df : TransformDivisor K f := ⟨g,fac.analyticB,fac.left⟩
  have dg : TransformDivisor K g := ⟨f,fac.analyticA,fun u => (fac.left u).trans (mul_comm _ _)⟩
  obtain ⟨d,af,nf⟩ := actual_jet hK df fac.analyticA b.frame pb uf b.dir
  obtain ⟨l,ag,ng⟩ := actual_jet hK dg fac.analyticB a.frame pa ug a.dir
  refine ⟨d,l,af,ag,fun v => ?_⟩
  obtain ⟨P,Q,row,other⟩ := fac.paired_rows hK (baseAxis_real b.frame b.dir)
    (baseAxis_real a.frame a.dir) af ag nf ng (Liu.axis v) (a.contact_limit hK) (b.contact_limit hK)
  let W := commonPlane (summand r) (summand s)
  obtain ⟨N,hn⟩ := W.exists_isCompl
  have ret : ∀ z : W, W.projectionOnto N hn z = z := by
    intro z
    rw [Submodule.projectionOnto_apply_left]
  obtain ⟨sf,sg⟩ := fac.shift_bounds hK hL
  have nq : (Q 0).coeff l ≠ 0 := nonzero_at_contact (R := fun _ => Q 0) hK spl.sum kr vr ks vs dr ds
    (show W = commonPlane (summand r) (summand s) from rfl) dim pb pa ret hx hy lb la
    (at_origin other) (at_origin row) (fun u => (fac.left u).trans (mul_comm _ _)) sg sf ag ng af
  have np : (P 0).coeff d ≠ 0 := by
    rw [add_comm x y] at la lb
    exact nonzero_at_contact (R := fun _ => P 0) hK (spl.sum.trans (add_comm _ _)) ks vs kr vr ds dr
      (show W = commonPlane (summand s) (summand r) from inf_comm _ _) dim pa pb ret hy hx la lb
      (at_origin row) (at_origin other) fac.left sf sg af nf ag
  exact ⟨P,Q,row,other,np,nq,contact_means hK hL fac spl.sum rates kr ks hk gf gg hx hy
    pa pb la lb af ag row other np nq⟩

end Matheron.Boundary
