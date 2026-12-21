import OneInterior
import TransportLines
import ScaleLift
import TrackedGrid

/-! Lift a single tracked contact and a fixed family into the same
two-dimensional subspace. Pull the resulting boundary measure back
to the centred sum in the chart. -/
open Module Matheron.FourRays
open Set Filter Matheron.Boundary Matheron.Liu Matheron.Contact Matheron.Mean
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Z" => (E₆ →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)
local notation "Frame" => (E₆ ≃L[ℝ] (X × EuclideanSpace ℝ (Fin 4)))

local notation "Y" => EuclideanSpace ℝ (Fin 4)

variable {I J : Set (X × X)} {P Q : Set E₆} {p q : E₆} {π : E₆ →ₗ[ℝ] X}
    {A B : Frame} {φ : E₆ ≃L[ℝ] Coords}


variable {K : Set E₆} {W : Submodule ℝ E₆} {σ : E₆ →ₗ[ℝ] W}

theorem located_of_tracked (sum : K = Q+P) (hq : q ∈ Q)
    (ka : ∀ z, π z = 0 ↔ z ∈ directions Q)
    (h : X → X × X) (base_eq : ∀ z ∈ P, (φ (z-p)).1 = h (π (z-p)))
    (same : W = commonPlane P Q) (ret : ∀ z : W, σ z = z)
    (η : X →ₗ[ℝ] W) (hη : ∀ w, (η w : E₆) = φ.symm ((0,0),w))
    {F : Family (plot π (fibreMap φ) P p)}
    (tracked : Tracked K P Q π (fibreMap φ) p F) (i : F.idx) :
    ∃ c : BaseContact K, LocatedAt Q P c (η '' F.sets i) := by
  subst W
  obtain ⟨c,x,hx,_,ma,dir,loc⟩ := (tracked i).2
  have proj : ∀ z, (c.frame z).1 = 0 ↔ z ∈ directions Q :=
    fun z => by rw [ma]; exact ka z
  have eq : F.index i.1 i.1.property i.2 i.2.ne = i := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change (i.2 : ℝ) / |(i.2 : ℝ)| = (i.2 : ℝ)
    rw [i.2.property,div_one]
  have copy := F.lift_copy ma h base_eq i.1 i.1.property i.2 i.2.ne
  rw [eq,liftFibre_image c.frame η hη] at copy
  have cp : StrictCopy (c.frame '' P) (inFibre c.frame (η '' F.sets i)) c.dir := by
    rw [dir]
    exact copy
  have pos := loc q hq
  rw [add_comm x q] at pos
  have model := exposed_model sum c.body hq hx rfl ret proj
    (fun z hz e => (c.unique z hz e).trans pos) cp
  rw [retract_inFibre ret (fun w => (proj w).mpr w.property.2)] at model
  exact ⟨c,proj,q,hq,x,hx,pos,model⟩

/-- The planar inequality in the possible coordinates of the common
plane. Its quantifiers do not involve a grid or a factorization. -/
def PlaneTest (C : Set X) :=
  ∀ (W : Submodule ℝ E₆) (e : X ≃L[ℝ] ↥W) (v : W), VariationTest (shifted (e '' C) v)

theorem fixed_spectrum {ρ : E₆ →ₗ[ℝ] X}
    (hK : Body K) (sum : K = P+Q)
    (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dq : finrank ℝ (directions Q) = 4) (dim : finrank ℝ (commonPlane P Q) = 2)
    (hp : p ∈ P) (ma : ∀ z, (A z).1 = π z)
    (ka : ∀ z, π z = 0 ↔ z ∈ directions Q) (kb : ∀ z, ρ z = 0 ↔ z ∈ directions P)
    (ha hb : X → X × X) (ba : ∀ z ∈ P, (φ (z-p)).1 = ha (π (z-p)))
    (bb : ∀ z ∈ Q, (φ (z-q)).1 = hb (ρ (z-q)))
    (into : ∀ w, φ.symm ((0,0),w) ∈ commonPlane P Q)
    {F : Family (plot π (fibreMap φ) P p)} {G : Family (plot ρ (fibreMap φ) Q q)}
    (fixed : F.Fixed) (tracked : Tracked K Q P ρ (fibreMap φ) q G)
    (areas : ContactAreas K P Q) (no : ¬ Splits (K-K)) (lines : LinesAtContacts K P Q)
    (i : F.idx) (j : G.idx) : SharedLines (G.sets j) (F.sets i + G.sets j) ∧
      (F.sets i = 0 → ¬ PlaneTest (G.sets j)) ∧
      ((interior (F.sets i)).Nonempty ∨ (interior (G.sets j)).Nonempty) := by
  let R := commonPlane P Q
  let ψ := φ.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ (X × X) X)
  let η := ψ.codRestrict R into
  have hη (w : X) : (η w : E₆) = φ.symm ((0,0),w) := rfl
  have inj : Function.Injective η := by
    intro x y he
    have e := congrArg (fun w : R => (w : E₆)) he
    rw [hη,hη] at e
    exact congrArg Prod.snd (φ.symm.injective e)
  have sur : Function.Surjective η :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := η)
      (by rw [finrank_euclideanSpace_fin];exact dim.symm)).mp inj
  let e := (LinearEquiv.ofBijective η ⟨inj,sur⟩).toContinuousLinearEquiv
  obtain ⟨N,hN⟩ := R.exists_isCompl
  let σ := R.projectionOnto N hN
  have ret : ∀ z : R, σ z = z := fun z => by unfold σ; rw [Submodule.projectionOnto_apply_left]
  have copies := F.lift_at fixed ma ha ba i
  rw [liftFibre_image A η hη] at copies
  have proj : ∀ z, (A z).1 = 0 ↔ z ∈ directions Q := fun z => by rw [ma]; exact ka z
  have minP := copies.paired (kp.image A.continuous)
  obtain ⟨_,ne⟩ := minP.data (kp.image A.continuous)
  obtain ⟨b,mb⟩ := model_at_minimum hK (sum.trans (add_comm _ _)) kp vp dq rfl ret proj ne minP
  rw [retract_inFibre ret (fun w => (proj w).mpr w.property.2)] at mb
  obtain ⟨a,ma'⟩ := located_of_tracked sum hp kb hb bb (inf_comm _ _) ret η hη tracked j
  have body := areas.full_models rfl kp vp kq vq ma' mb.toLocatedAt
  rw [add_comm] at body
  obtain ⟨v,shared,stop⟩ := lines.shared_at hK sum kp vp kq vq dq rfl dim ret no ma' mb body
  constructor
  · apply SharedLines.pull e v ((F.shape i).isCompact.add (G.shape j).isCompact)
    rw [image_add]
    exact shared
  constructor
  · intro pt test
    apply stop _ (test R e v)
    rw [pt]
    change η '' ({0} : Set X) = {0}
    rw [image_singleton,map_zero]
  have zero {D : Set (X × X)} (H : Family D) (t : H.idx) : 0 ∈ η '' H.sets t :=
    ⟨0,(H.shape t).zero_mem_of_symmetric (fun y hy => by
      change -y ∈ (H.shape t : Set X)
      rw [← H.symmetric t]
      exact neg_mem_neg.mpr hy),map_zero _⟩
  have full := lines.one_interior hK sum kp vp dq rfl dim ret ma' mb
    ((G.shape j).isCompact.image e.continuous) ((G.shape j).convex.linear_image η)
    (zero G j) (by rw [← Set.image_neg,Family.sets,G.symmetric]) ((F.shape i).isCompact.image e.continuous)
    ((F.shape i).convex.linear_image η) (zero F i) body
  have pull {S : Set X} (h : (interior (η '' S)).Nonempty) : (interior S).Nonempty := by
    change (interior (e.toHomeomorph '' S)).Nonempty at h
    rw [← e.toHomeomorph.image_interior] at h
    exact h.of_image
  exact full.imp pull pull

end Matheron.DoubleTilt
