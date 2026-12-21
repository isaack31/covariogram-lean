import CentralFibres
import SplitChart

/-! A centre in a four-dimensional section descends to the actual
two-dimensional section in the shared chart. No lower bound on
the dimension of that section is required. -/

open Set Filter Matheron.Boundary Matheron.Liu Matheron.Contact Matheron.Mean
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Z" => (E₆ →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)
local notation "Frame" => (E₆ ≃L[ℝ] (X × EuclideanSpace ℝ (Fin 4)))

variable {P Q K L : Set E₆} {p q : E₆} {f g : Z → ℂ}
    {π σ : E₆ →ₗ[ℝ] X} {A B : Frame}

/-- The two horizontal polynomial hypotheses give centres in the
two auxiliary frames unless the body already splits. -/
theorem frame_centres (hK : Body K) (hL : Body L) (fac : Factorization K L f g)
    (split : PlaneOverlap K L P Q) (no : ¬ Splits K) (hp : p ∈ P) (hq : q ∈ Q)
    (uf : UniformExpansion (recentered f p) {i | ∀ z ∈ directions P, i z = 0})
    (ug : UniformExpansion (recentered g q) {i | ∀ z ∈ directions Q, i z = 0})
    (ka : ∀ z, (A z).1 = 0 ↔ z ∈ directions Q)
    (kb : ∀ z, (B z).1 = 0 ↔ z ∈ directions P) :
    GenericCentres (A '' P) ∧ GenericCentres (B '' Q) := by
  obtain ⟨spl,dp,dq,dim,_⟩ := split
  have diff : L = P + -Q := by rw [spl.diff, sub_eq_add_neg]
  refine ⟨generic_centres hK hL fac spl.sum diff spl.right.1 spl.right.2.1
    spl.right.2.2 spl.left.1 spl.left.2.1 dq dp (by rw [inf_comm]; exact dim) ka hq
    (.of_forall fun _ _ _ => section_polynomial_of_expansion ka ug _) no,?_⟩
  have rev : -L = Q + -P := by rw [diff,neg_add,neg_neg,add_comm]
  refine generic_centres hK (reflected_body hL) (fac.exchange hL)
    (spl.sum.trans (add_comm _ _)) rev spl.left.1 spl.left.2.1 spl.left.2.2
    spl.right.1 spl.right.2.1 dp dq dim kb hp (.of_forall ?_) no
  intro r b _ ξ
  obtain ⟨R,hR⟩ := section_polynomial_of_expansion kb uf (b • (unit2 0 + r • unit2 1)) ξ
  refine ⟨Polynomial.C (g 0) * R,fun t => ?_⟩
  rw [Polynomial.eval_C_mul,← hR,recentered,recentered]
  ring

/-- Subtracting the origin of the plot changes the double centre by
twice the corresponding translation. -/
theorem centre_in_plot (ma : ∀ z, (A z).1 = π z)
    {x y u : X} (peak : strictPeak (A '' P) u x)
    (centre : HasCentre (sec4 (A '' P) x))
    (sup : supportsAt (base (plot π σ P p)) y u) :
    HasCentre (sliceAt (plot π σ P p) y) := by
  obtain ⟨c,hc⟩ := centre
  let d := A.symm (x+x,c)
  apply Fibre.centre_of_closed (σ (d-p-p))
  rintro t ⟨z,hz,eq⟩
  change (π (z-p),σ (z-p)) = (y,t) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have matchX : (A z).1 = x := by
    refine peak.2 _ ⟨_,⟨z,hz,rfl⟩,rfl⟩ ?_
    obtain ⟨_,⟨v,hv,rfl⟩,rfl⟩ := peak.1
    have le := sup (π (v-p)) ⟨_,⟨v,hv,rfl⟩,rfl⟩
    rwa [ma,ma,← sub_le_sub_iff_right ⟪u,π p⟫,← inner_sub_right,← inner_sub_right,
      ← map_sub,← map_sub]
  have atZ : (A z).2 ∈ sec4 (A '' P) x := ⟨z,hz,by rw [← matchX]⟩
  obtain ⟨z',hz',hzx⟩ := (hc _).mp atZ
  have sum : z' + z = d := by
    apply A.injective
    rw [map_add,hzx,show A d = (x+x,c) from A.apply_symm_apply _]
    exact Prod.ext (congrArg (x+·) matchX) (sub_add_cancel _ _)
  have same : π z' = π z := by rw [← ma,← ma,hzx,matchX]
  refine ⟨z',hz',Prod.ext ?_ ?_⟩
  · change π (z'-p) = π (z-p)
    rw [map_sub,map_sub,same]
  · change σ (z'-p) = σ (d-p-p) - σ (z-p)
    rw [← map_sub,← sum]
    congr 1
    abel

/-- A point or a segment is treated in the same way as a full section. -/
theorem centre_shape {S : Set X} (k : IsCompact S) (v : Convex ℝ S) (n : S.Nonempty)
    (h : HasCentre S) : ∃ (C : Figure) (a : X), S = (C : Set X) + {a} ∧ -(C : Set X) = C := by
  obtain ⟨c,hc⟩ := h
  let a := (1/2 : ℝ) • c
  have twice : a+a = c := by rw [← add_smul]; norm_num
  let C : Figure := ⟨{-a} + S,(convex_singleton _).add v,isCompact_singleton.add k,
    (singleton_nonempty _).add n⟩
  refine ⟨C,a,?_,?_⟩
  · change S = {-a} + S + {a}
    rw [add_comm _ S,add_assoc,singleton_add_singleton,neg_add_cancel]
    simp
  have closed (x : X) (hx : x ∈ (C : Set X)) : -x ∈ (C : Set X) := by
    obtain ⟨u,hu,w,hw,rfl⟩ := hx
    refine ⟨-a,rfl,c-w,(hc w).mp hw,?_⟩
    rw [mem_singleton_iff.mp hu]
    change -a + (c-w) = -(-a+w)
    rw [← twice]
    abel
  exact Set.ext fun x => ⟨fun h => neg_neg x ▸ closed (-x) h,closed x⟩

end Matheron.DoubleTilt
