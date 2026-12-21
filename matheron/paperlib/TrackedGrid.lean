import CentredGrid
import ContactRay

/-! Restrict both slope families once, retaining the original centred
shapes, the polynomial identities and both signs. The physical contacts
and the concentration estimates are then available on every edge. -/
open Set Filter Matheron.Boundary Matheron.Liu Matheron.Contact Matheron.Mean
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Coords" => ((X × X) × X)
local notation "Frame" => (E ≃L[ℝ] (X × EuclideanSpace ℝ (Fin 4)))
variable {I J : Set (X × X)} {F : Family I} {G : Family J}
    {K P Q : Set E} {p : E} {π σ : E →ₗ[ℝ] X}

def keep {R : Set ℝ} (F : Family I) (h : R ∈ residual ℝ) : Family I :=
  let j : Rays (F.slopes ∩ R) → F.idx := fun i => (⟨i.1,i.1.property.1⟩,i.2)
  ⟨_,inter_mem F.generic h,F.point ∘ j,fun i => F.exposed (j i),F.shape ∘ j,
    F.shift ∘ j,fun i => F.section_eq (j i),fun i => F.symmetric (j i),
    fun i k => F.same (j i) (j k)⟩

theorem keep_grid (h : CentredGrid F G) {R S : Set ℝ}
    (hr : R ∈ residual ℝ) (hs : S ∈ residual ℝ) :
    CentredGrid (keep F hr) (keep G hs) := by
  let a : (keep F hr).idx → F.idx := fun i => (⟨i.1,i.1.property.1⟩,i.2)
  let b : (keep G hs).idx → G.idx := fun i => (⟨i.1,i.1.property.1⟩,i.2)
  obtain ⟨d,e,pol⟩ := h.polynomials
  refine ⟨fun i j => h.body (a i) (b j),d,e,fun w => ?_⟩
  obtain ⟨U,V,du,dv,eq⟩ := pol w
  exact ⟨U ∘ a,V ∘ b,fun i => du (a i),fun j => dv (b j),fun i j => eq (a i) (b j)⟩

def Tracked (K P Q : Set E) (π σ : E →ₗ[ℝ] X) (p : E) (F : Family (plot π σ P p)) :=
  ∀ i : F.idx, Tracks (plot π σ P p) (normal i) (sliceAt (plot π σ P p) (F.point i)) ∧
    ∃ (c : BaseContact K) (x : E), x ∈ P ∧ π (x-p) = F.point i ∧
      (∀ u, (c.frame u).1 = π u) ∧ c.dir = normal i ∧ ∀ y ∈ Q, c.x = (c.frame (x+y)).1

private theorem keep_tracked (hK : Body K) (sum : K = P+Q)
    (ker : LinearMap.ker π = directions Q) (A : Frame) (ma : ∀ z, (A z).1 = π z)
    (k : IsCompact (plot π σ P p)) (cv : Convex ℝ (plot π σ P p))
    (d : Body (base (plot π σ P p))) (F : Family (plot π σ P p)) :
    ∃ (R : Set ℝ) (h : R ∈ residual ℝ), Tracked K P Q π σ p (keep F h) := by
  obtain ⟨R,h,good⟩ := eventually_iff_exists_mem.mp (tracked_positions hK sum ker A ma k cv d)
  refine ⟨R,h,fun i => ?_⟩
  have e := (keep F h).exposed i
  exact good i.1 i.1.property.2 i.2 _ e.1 e.2.1

theorem track_grid {φ : E ≃L[ℝ] Coords} {q : E} (hK : Body K) (sum : K = P+Q)
    (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dp : Module.finrank ℝ (directions P) = 4) (dq : Module.finrank ℝ (directions Q) = 4)
    (A B : Frame) (ma : ∀ z, (A z).1 = (φ z).1.1) (mb : ∀ z, (B z).1 = (φ z).1.2)
    (ka : LinearMap.ker (rowMap φ) = directions Q) (kb : LinearMap.ker (colMap φ) = directions P)
    {F : Family (plot (rowMap φ) (fibreMap φ) P p)}
    {G : Family (plot (colMap φ) (fibreMap φ) Q q)} (h : CentredGrid F G) :
    ∃ (U : Family (plot (rowMap φ) (fibreMap φ) P p))
      (V : Family (plot (colMap φ) (fibreMap φ) Q q)),
      CentredGrid U V ∧ Tracked K P Q (rowMap φ) (fibreMap φ) p U ∧
        Tracked K Q P (colMap φ) (fibreMap φ) q V := by
  have rev := sum.trans (add_comm _ _)
  obtain ⟨k,ci,di⟩ := plot_facts hK sum kp vp dq ka (fibreMap φ) p
  obtain ⟨l,cj,dj⟩ := plot_facts hK rev kq vq dp kb (fibreMap φ) q
  obtain ⟨_,hr,tf⟩ := keep_tracked hK sum ka A ma k ci di F
  obtain ⟨_,hs,tg⟩ := keep_tracked hK rev kb B mb l cj dj G
  exact ⟨_,_,keep_grid h hr hs,tf,tg⟩

end Matheron.DoubleTilt
