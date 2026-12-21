import SplitChart
import ContactMinima
import GenericFibre

/-! Intersect the slopes of the matrix with the generic volume
contacts of the original body. The latter give interior for all
pairs at once, without any individual dimension assumption. -/

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)

open Matheron.Boundary Matheron.Liu
local notation "Coords" => ((X × X) × X)
variable {I J : Set (X × X)}
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Z" => (E₆ →L[ℝ] ℂ)
variable {K L : Set E₆} {p q : E₆} {φ : E₆ ≃L[ℝ] Coords} {f g : Z → ℂ}

open Module Matheron.Contact Matheron.Mean Matheron.FourRays
local notation "Frame" => (E₆ ≃L[ℝ] (X × EuclideanSpace ℝ (Fin 4)))
variable {P Q : Set E₆} {π : E₆ →ₗ[ℝ] X}

private def Admits (K : Set E₆) (π : E₆ →ₗ[ℝ] X) (s : ℝ) :=
  ∀ r : Sign, ∃ c : BaseContact K,
    (∀ z, (c.frame z).1 = π z) ∧ c.dir = (r:ℝ) • ray s

private theorem generic_admits (hK : Body K) (sum : K = P+Q)
    (ker : LinearMap.ker π = directions Q)
    (A : Frame) (matchA : ∀ z, (A z).1 = π z) :
    ∀ᶠ s in residual ℝ, Admits K π s := by
  have cv : Convex ℝ (A '' K) := hK.convex.linear_image A.toLinearEquiv.toLinearMap
  have proj (z) : (A z).1 = 0 ↔ z ∈ directions Q := by
    rw [matchA,← ker,LinearMap.mem_ker]
  filter_upwards [generic_section_mean (hK.compact.image A.continuous) cv (frame_body A hK)]
    with s h r
  obtain ⟨x,⟨_,⟨z,hz,rfl⟩,rfl⟩,face,avg⟩ := h r r.ne
  rw [sum] at hz
  obtain ⟨p,hp,q,hq,rfl⟩ := hz
  have pos := sum_fibre_pos hK (sum.trans (add_comm _ _)) proj hq hp
    (congrArg (fun z => (A z).1) (add_comm p q))
  exact ⟨⟨A,(r:ℝ) • ray s,_,frame_body A hK,face,pos,avg⟩,matchA,rfl⟩

private theorem position (sum : K = P+Q) (ker : LinearMap.ker π = directions Q)
    {x y : E₆} (hx : x ∈ P) (hy : y ∈ Q) {σ : E₆ →ₗ[ℝ] X} {c : BaseContact K}
    (matchA : ∀ z, (c.frame z).1 = π z)
    (sup : supportsAt (base (plot π σ P p)) (π (x-p)) c.dir) :
    c.x = (c.frame (x+y)).1 := by
  apply Eq.symm
  apply c.unique _ ⟨_,⟨x+y,by rw [sum]; exact ⟨x,hx,y,hy,rfl⟩,rfl⟩,rfl⟩
  apply le_antisymm
  · have le := c.body.le_support 0 c.dir (show (c.frame (x+y)).1 ∈ Prod.fst '' (c.frame '' K) from
      ⟨_,⟨x+y,by rw [sum]; exact ⟨x,hx,y,hy,rfl⟩,rfl⟩,rfl⟩)
    rwa [sub_zero] at le
  obtain ⟨_,⟨_,⟨w,hw,rfl⟩,rfl⟩,eq,_⟩ := c.body.max_support 0 c.dir
  rw [sum] at hw
  obtain ⟨a,ha,b,hb,rfl⟩ := hw
  have shift : π b = π y := by
    have mem : b-y ∈ directions Q := Submodule.subset_span ⟨b,hb,y,hy,rfl⟩
    rwa [← ker,LinearMap.mem_ker,map_sub,sub_eq_zero] at mem
  have h := sup (π (a-p)) ⟨_,⟨a,ha,rfl⟩,rfl⟩
  simp only [map_sub,inner_sub_right] at h
  rw [sub_zero] at eq
  refine eq.trans_le ?_
  rw [matchA,matchA,map_add,map_add,shift,inner_add_right,inner_add_right]
  linarith only [h]

/-- On one residual set, every supporting point on either orientation
has a physical base contact and the transverse slices track it. -/
theorem tracked_positions (hK : Body K) (sum : K = P+Q)
    (ker : LinearMap.ker π = directions Q)
    (A : Frame) (matchA : ∀ z, (A z).1 = π z)
    {σ : E₆ →ₗ[ℝ] X} (k : IsCompact (plot π σ P p)) (cv : Convex ℝ (plot π σ P p))
    (d : Body (base (plot π σ P p))) :
    ∀ᶠ s in residual ℝ, ∀ b : Sign, ∀ z ∈ base (plot π σ P p),
      supportsAt (base (plot π σ P p)) z ((b:ℝ) • ray s) →
      Tracks (plot π σ P p) ((b:ℝ) • ray s) (sliceAt (plot π σ P p) z) ∧
      ∃ (c : BaseContact K) (x : E₆), x ∈ P ∧ π (x-p) = z ∧
        (∀ u, (c.frame u).1 = π u) ∧ c.dir = (b:ℝ) • ray s ∧
        ∀ y ∈ Q, c.x = (c.frame (x+y)).1 := by
  filter_upwards [generic_admits hK sum ker A matchA,generic_tracks k cv d] with s h t b z hz sup
  obtain ⟨c,mc,dc⟩ := h b
  obtain ⟨w,_,_,one,tr⟩ := t b b.ne
  have eq : z = w := by
    apply one _ hz
    obtain ⟨a,ha,ea,_⟩ := d.max_support 0 ((b:ℝ) • ray s)
    have le := d.le_support 0 ((b:ℝ) • ray s) hz
    rw [sub_zero] at le ea
    exact le_antisymm le (ea.trans_le (sup a ha))
  refine ⟨by rw [eq]; exact tr,?_⟩
  obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := hz
  exact ⟨c,x,hx,rfl,mc,dc,fun y hy =>
    position (p := p) (σ := σ) (c := c) sum ker hx hy mc (by rw [dc]; exact sup)⟩

private theorem lift_interior (ka : ∀ z, (φ z).1.1 = 0 ↔ z ∈ directions Q)
    (kb : ∀ z, (φ z).1.2 = 0 ↔ z ∈ directions P)
    (dim : finrank ℝ (commonPlane P Q) = 2) {x y : E₆}
    (pos : (interior (sectionAt P (commonPlane P Q) x + sectionAt Q (commonPlane P Q) y)).Nonempty)
    (p q : E₆) :
    (interior (sliceAt (plot (rowMap φ) (fibreMap φ) P p) (rowMap φ (x-p)) +
      sliceAt (plot (colMap φ) (fibreMap φ) Q q) (colMap φ (y-q)))).Nonempty := by
  let W := commonPlane P Q
  let σ := fibreMap φ
  let F := σ.comp W.subtype
  have inj : Function.Injective F := by
    intro a b eq
    apply Subtype.ext
    apply φ.injective
    exact Prod.ext (Prod.ext (((ka _).mpr a.property.2).trans ((ka _).mpr b.property.2).symm)
      (((kb _).mpr a.property.1).trans ((kb _).mpr b.property.1).symm)) eq
  let e := (LinearEquiv.ofInjectiveOfFinrankEq F inj (by simpa using dim)).toContinuousLinearEquiv
  let t := σ (x-p) + σ (y-q)
  let f := fun u : W => t + e u
  have op : IsOpenMap f := (Homeomorph.addLeft t).isOpenMap.comp e.isOpenMap
  refine ((pos.image f).mono (op.image_interior_subset _)).mono (interior_mono ?_)
  rintro _ ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
  have first_eq : rowMap φ (x+(a:E₆)-p) = rowMap φ (x-p) := by
    rw [show x+(a:E₆)-p = x-p+a by abel,map_add,show rowMap φ a = 0 from (ka _).mpr a.property.2,add_zero]
  have second_eq : colMap φ (y+(b:E₆)-q) = colMap φ (y-q) := by
    rw [show y+(b:E₆)-q = y-q+b by abel,map_add,show colMap φ b = 0 from (kb _).mpr b.property.1,add_zero]
  refine ⟨σ (x+a-p),⟨x+a,ha,Prod.ext first_eq rfl⟩,σ (y+b-q),⟨y+b,hb,Prod.ext second_eq rfl⟩,?_⟩
  change σ (x+a-p) + σ (y+b-q) = σ (x-p) + σ (y-q) + e (a+b)
  rw [map_add e,show e a = σ a from rfl,show e b = σ b from rfl]
  simp only [map_add,map_sub]
  abel

/-- The good slopes for one axis are chosen independently of the
other axis. The sum has interior even if one summand is a point. -/
def FullPairs (I J : Set (X × X)) :=
  ∃ R S : Set ℝ, R ∈ residual ℝ ∧ S ∈ residual ℝ ∧
    ∀ (s : Rays R) (t : Rays S) (x y : X), x ∈ base I → y ∈ base J →
      supportsAt (base I) x (normal s) → supportsAt (base J) y (normal t) →
      (interior (sliceAt I x + sliceAt J y)).Nonempty

theorem full_pairs (hK : Body K) (hL : Body L) (fac : Factorization K L f g)
    (split : PlaneOverlap K L P Q)
    (uf : UniformExpansion (recentered f p) {i | ∀ z ∈ directions P, i z = 0})
    (ug : UniformExpansion (recentered g q) {i | ∀ z ∈ directions Q, i z = 0})
    (A B : Frame) (ma : ∀ z, (A z).1 = (φ z).1.1) (mb : ∀ z, (B z).1 = (φ z).1.2)
    (ka : ∀ z, (φ z).1.1 = 0 ↔ z ∈ directions Q)
    (kb : ∀ z, (φ z).1.2 = 0 ↔ z ∈ directions P) :
    FullPairs (plot (rowMap φ) (fibreMap φ) P p) (plot (colMap φ) (fibreMap φ) Q q) := by
  obtain ⟨spl,dp,dq,dim,_⟩ := split
  have ra : LinearMap.ker (rowMap φ) = directions Q := SetLike.ext fun z => ka z
  have rb : LinearMap.ker (colMap φ) = directions P := SetLike.ext fun z => kb z
  have qs := spl.sum.trans (add_comm _ _)
  obtain ⟨R,hr,ar⟩ := eventually_iff_exists_mem.mp (generic_admits hK spl.sum ra A ma)
  obtain ⟨S,hs,bs⟩ := eventually_iff_exists_mem.mp (generic_admits hK qs rb B mb)
  refine ⟨R,S,hr,hs,?_⟩
  rintro s t _ _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ ⟨_,⟨y,hy,rfl⟩,rfl⟩ sx sy
  obtain ⟨c,mc,dc⟩ := ar s.1 s.1.property s.2
  obtain ⟨d,md,dd⟩ := bs t.1 t.1.property t.2
  have hc := position (p := p) (σ := fibreMap φ) (c := c) spl.sum ra hx hy mc (by rw [dc]; exact sx)
  have hd := position (p := q) (σ := fibreMap φ) (c := d) qs rb hy hx md (by rw [dd]; exact sy)
  rw [add_comm x y] at hc
  let W := commonPlane P Q
  obtain ⟨N,hn⟩ := W.exists_isCompl
  have ret : ∀ z : W, W.projectionOnto N hn z = z := by
    intro z
    rw [Submodule.projectionOnto_apply_left]
  have pc (z) : (c.frame z).1 = 0 ↔ z ∈ directions Q := by rw [mc]; exact ka z
  have pd (z) : (d.frame z).1 = 0 ↔ z ∈ directions P := by rw [md]; exact kb z
  have pos := contact_area_pos hK hL fac qs spl.right.1 spl.right.2.1 spl.left.1 spl.left.2.1
    dq dp (show W = commonPlane Q P from inf_comm _ _) dim ret pc pd uf ug hy hx hc hd
  rw [add_comm] at pos
  exact lift_interior ka kb dim (full_of_positive
    ((section_convex spl.left.2.1 W x).add (section_convex spl.right.2.1 W y)) pos) p q

/-- Interior and polynomial factorization precede the hypotheses on
centres, countability and variation. The degrees and both residual sets
are chosen once for all subfamilies, translations and vertical tilts. -/
def PositiveContacts (I J : Set (X × X)) :=
    ∃ (d e : ℕ) (R S : Set ℝ) (z : Rays R → X) (w : Rays S → X),
      R ∈ residual ℝ ∧ S ∈ residual ℝ ∧ Exposes I R z ∧ Exposes J S w ∧
      (∀ s t, (interior (sliceAt I (z s) + sliceAt J (w t))).Nonempty) ∧
      ∀ {ι κ : Type} (x : ι → Rays R) (y : κ → Rays S) (C : ι → Figure) (D : κ → Figure)
        (α : ι → X) (β : κ → X),
        let A := fun i => (C i : Set X)
        let B := fun j => (D j : Set X)
        (∀ i, sliceAt I (z (x i)) = A i + {α i}) →
        (∀ j, sliceAt J (w (y j)) = B j + {β j}) →
        SlopeProduct (fun i => ((x i).1 : ℝ)) (fun j => ((y j).1 : ℝ)) A B d e ∧
        ((∀ i j, -(A i + B j) = A i + B j) →
        ¬ (range (fun i => ((x i).1 : ℝ))).Countable → ¬ (range (fun j => ((y j).1 : ℝ))).Countable →
        (range A).Countable → (range B).Countable →
        (¬ ∀ i k, C i = C k) → (¬ ∀ j l, D j = D l) →
        (∀ i, FiniteHull (A i)) ∧ ∀ j, FiniteHull (B j))

theorem translated_body {A B : Figure} {s t : X}
    (h : (interior (((A : Set X) + {s}) + ((B : Set X) + {t}))).Nonempty) :
    Body ((A : Set X) + (B : Set X)) := by
  refine ⟨A.convex.add B.convex,A.isCompact.add B.isCompact,?_⟩
  rw [show (A : Set X) + {s} + ((B : Set X) + {t}) =
    ((A : Set X) + (B : Set X)) + {s+t} by rw [← singleton_add_singleton]; ac_rfl,
    add_singleton] at h
  change (interior ((Homeomorph.addRight (s+t)) '' ((A : Set X) + (B : Set X)))).Nonempty at h
  rw [← Homeomorph.image_interior] at h
  exact h.of_image

theorem positive_contacts (m : MatrixContacts I J) (fp : FullPairs I J) :
    PositiveContacts I J := by
  obtain ⟨d,e,R,S,z,w,hr,hs,ex,ey,pol⟩ := m
  obtain ⟨D,E,hd,he,full⟩ := fp
  let i : Rays (R ∩ D) → Rays R := fun t => (⟨t.1,t.1.property.1⟩,t.2)
  let j : Rays (S ∩ E) → Rays S := fun t => (⟨t.1,t.1.property.1⟩,t.2)
  let k : Rays (R ∩ D) → Rays D := fun t => (⟨t.1,t.1.property.2⟩,t.2)
  let l : Rays (S ∩ E) → Rays E := fun t => (⟨t.1,t.1.property.2⟩,t.2)
  have both (s t) := full (k s) (l t) _ _ (ex (i s)).1 (ey (j t)).1
    (ex (i s)).2.1 (ey (j t)).2.1
  refine ⟨d,e,R ∩ D,S ∩ E,z ∘ i,w ∘ j,inter_mem hr hd,inter_mem hs he,
    fun s => ex (i s),fun t => ey (j t),both,?_⟩
  intro ι κ x y C D' α β A B ha hb
  have body (a b) : Body (A a + B b) := by
    have h : (interior (sliceAt I ((z ∘ i) (x a)) + sliceAt J ((w ∘ j) (y b)))).Nonempty :=
      both (x a) (y b)
    rw [ha,hb] at h
    exact translated_body (A := C a) (B := D' b) h
  have grid := pol (i ∘ x) (j ∘ y) A B α β ha hb body
  refine ⟨grid,?_⟩
  intro sym mx my ca cb left right
  have m' : ContactMatrix (fun a => ((x a).1 : ℝ)) (fun b => ((y b).1 : ℝ)) A B d e :=
    Eventually.of_forall grid
  exact m'.polygonal_of_variation (C := C) (T := D') body sym mx my ca cb left right

/-- Keep the two auxiliary frames when the four-dimensional contact
theorems will also be used. -/
theorem overlap_frames (hK : Body K) (hL : Body L) (fac : Factorization K L f g)
    (split : PlaneOverlap K L P Q) (hp : p ∈ P) (hq : q ∈ Q)
    (uf : UniformExpansion (recentered f p) {i | ∀ z ∈ directions P, i z = 0})
    (ug : UniformExpansion (recentered g q) {i | ∀ z ∈ directions Q, i z = 0}) :
    ∃ (φ : E₆ ≃L[ℝ] Coords) (A B : Frame),
      (∀ z, (A z).1 = (φ z).1.1) ∧ (∀ z, (B z).1 = (φ z).1.2) ∧
      (∀ z, (φ z).1.1 = 0 ↔ z ∈ directions Q) ∧ (∀ z, (φ z).1.2 = 0 ↔ z ∈ directions P) ∧
      let I := plot (rowMap φ) (fibreMap φ) P p
      let J := plot (colMap φ) (fibreMap φ) Q q
      IsCompact I ∧ Convex ℝ I ∧ IsCompact J ∧ Convex ℝ J ∧
      Chart K I J φ (p+q) ∧ PositiveContacts I J := by
  obtain ⟨spl,dp,dq,dim,rest⟩ := split
  obtain ⟨φ,A,B,ma,mb,ka,kb⟩ := choose_frame dp dq dim
  have ra : LinearMap.ker (rowMap φ) = directions Q := SetLike.ext fun z => ka z
  have rb : LinearMap.ker (colMap φ) = directions P := SetLike.ext fun z => kb z
  obtain ⟨k,ci,di⟩ := plot_facts hK spl.sum spl.left.1 spl.left.2.1 dq ra (fibreMap φ) p
  obtain ⟨l,cj,dj⟩ := plot_facts hK (spl.sum.trans (add_comm _ _)) spl.right.1 spl.right.2.1
    dp rb (fibreMap φ) q
  have chart := chart_of_sum spl.sum hp hq ka kb
  refine ⟨φ,A,B,ma,mb,ka,kb,k,ci,l,cj,chart,positive_contacts ?_ (full_pairs hK hL fac
    ⟨spl,dp,dq,dim,rest⟩ uf ug A B ma mb ka kb)⟩
  refine residual_matrix hK hL fac k l ci cj di dj chart
    (restrict_expansion uf ?_) (restrict_expansion ug ?_)
  · intro v z hz
    rw [second,ContinuousLinearMap.adjoint_inner_left]
    change ⟪v,(φ z).1.2⟫ = 0
    rw [(kb _).mpr hz,inner_zero_right]
  · intro v z hz
    rw [first,ContinuousLinearMap.adjoint_inner_left]
    change ⟪v,(φ z).1.1⟫ = 0
    rw [(ka _).mpr hz,inner_zero_right]

/-- The selected rank-four summands yield one common chart, with a
residual set of slopes on each base and both signs at each slope. -/
theorem polygonal_of_overlap (hK : Body K) (hL : Body L) (fac : Factorization K L f g)
    (split : PlaneOverlap K L P Q) (hp : p ∈ P) (hq : q ∈ Q)
    (uf : UniformExpansion (recentered f p) {i | ∀ z ∈ directions P, i z = 0})
    (ug : UniformExpansion (recentered g q) {i | ∀ z ∈ directions Q, i z = 0}) :
    ∃ φ : E₆ ≃L[ℝ] Coords,
      (∀ z, (φ z).1.1 = 0 ↔ z ∈ directions Q) ∧ (∀ z, (φ z).1.2 = 0 ↔ z ∈ directions P) ∧
      let I := plot (rowMap φ) (fibreMap φ) P p
      let J := plot (colMap φ) (fibreMap φ) Q q
      Chart K I J φ (p+q) ∧ PositiveContacts I J := by
  obtain ⟨φ,_,_,_,_,ka,kb,_,_,_,_,chart,m⟩ :=
    overlap_frames hK hL fac split hp hq uf ug
  exact ⟨φ,ka,kb,chart,m⟩

end Matheron.DoubleTilt
