import CrossedEdges
import FourSplit
import SelectedSweeps
import ContactMinima

/-! The projected models need only attain a common lower bound at
one pair of opposite supports on each side. Other sections may have
different shapes and the two pairs need not use the same direction. -/
open Set MeasureTheory Module Filter Matheron.Contact Matheron.Liu Matheron.FourRays
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))
local notation "Pair" => ℝ × ℝ
variable {K L P Q : Set E}
    {e e' : Frame} {R S : Set Y} {f g : V → ℂ}

private theorem sum_centre {Z : Type} [AddCommGroup Z] {A B : Set Z}
    (a : HasCentre A) (b : HasCentre B) : HasCentre (A+B) := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  have closed (z) (hz : z ∈ A+B) : x+y-z ∈ A+B := by
    obtain ⟨u,hu,v,hv,rfl⟩ := hz
    exact ⟨_,(hx u).mp hu,_,(hy v).mp hv,by change x-u+(y-v) = x+y-(u+v); abel⟩
  exact ⟨x+y,fun z => ⟨closed z,fun h => sub_sub_cancel (x+y) z ▸ closed _ h⟩⟩

private theorem centered_model {W : Submodule ℝ E} {D : Set ↥W} (body : Body D) (cen : HasCentre D) :
    ∃ m : W, Body ({-m}+D) ∧ -({-m}+D) = {-m}+D := by
  obtain ⟨a,ha⟩ := cen
  let m := (1/2 : ℝ) • a
  have twice : m+m = a := by rw [← add_smul]; norm_num
  have cl (u : W) (hu : u ∈ {-m}+D) : -u ∈ {-m}+D := by
    obtain ⟨d,hd,w,hw,rfl⟩ := hu
    refine ⟨-m,rfl,a-w,(ha w).mp hw,?_⟩
    rw [mem_singleton_iff.mp hd]
    change -m + (a-w) = -(-m+w)
    rw [← twice]
    abel
  refine ⟨m,⟨(convex_singleton _).add body.convex,isCompact_singleton.add body.compact,?_⟩,
    Set.ext fun x => ⟨fun h => neg_neg x ▸ cl (-x) h,cl x⟩⟩
  have eq : {-m}+D = (Homeomorph.addLeft (-m)) '' D := by rw [singleton_add]; rfl
  rw [eq,← Homeomorph.image_interior]
  exact body.full.image _

variable {a b : C(E,ℝ)} {k : ℕ → ℕ}

theorem areas_of_expansions (hK : Body K) (hL : Body L)
    (rem : RemainingOverlap K L (summand a) (summand b)) (fact : Factorization K L f g)
    {p q : E} (ef : UniformExpansion (recentered f p) (horizontal a))
    (eg : UniformExpansion (recentered g q) (horizontal b)) :
    ContactAreas K (summand a) (summand b) := by
  obtain ⟨split,da,db,dim,_⟩ := rem.prior.plane
  intro W same c d pc pd x hx y hy cx dx
  obtain ⟨U,hu⟩ := W.exists_isCompl
  have ret : ∀ z : W, W.projectionOnto U hu z = z := by
    intro z
    rw [Submodule.projectionOnto_apply_left]
  rw [add_comm]
  rw [add_comm x y] at cx dx
  exact contact_area_pos hK hL fact (split.sum.trans (add_comm _ _))
    split.right.1 split.right.2.1 split.left.1 split.left.2.1 db da
    (same.trans (inf_comm _ _)) (by rw [same]; exact dim) ret pd pc ef eg hy hx dx cx

/-- In each chart require a translated copy in every fibre and equality
only at one strictly exposed pair. The two models can vary independently
by translation. Their sum has interior by the contact area theorem. -/
theorem sixProducts_of_paired_minima (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (sel : Surface.SelectedRates hK hL a b)
    (fact : Factorization K L f g) (hk : StrictMono k) (af : AxisGrowth f k a) (ag : AxisGrowth g k b)
    {p q : E} (ef : UniformExpansion (recentered f p) (horizontal a))
    (eg : UniformExpansion (recentered g q) (horizontal b))
    (pa : ∀ z, (e z).1 = 0 ↔ z ∈ directions (summand a))
    (pb : ∀ z, (e' z).1 = 0 ↔ z ∈ directions (summand b))
    (ga : PairedMinimum (e '' summand b) R) (gb : PairedMinimum (e' '' summand a) S) :
    SixProducts K L := by
  by_contra fail
  have notPair := mt productPair_iff_sixProducts.mp fail
  have rem := (sel.plane eq bad notPair).remaining hK hL eq bad notPair
  obtain ⟨split,da,db,dim,_⟩ := rem.prior.plane
  let W := commonPlane (summand a) (summand b)
  obtain ⟨N,hN⟩ := W.exists_isCompl
  let σ := W.projectionOnto N hN
  let U := frameFibre e σ '' R
  let T := frameFibre e' σ '' S
  have same : W = commonPlane (summand a) (summand b) := rfl
  have dw : finrank ℝ W = 2 := dim
  have ret : ∀ z : W, σ z = z := by
    intro z
    unfold σ
    rw [Submodule.projectionOnto_apply_left]
  have sw : W = commonPlane (summand b) (summand a) := same.trans (inf_comm _ _)
  have no := rem.prior.common
  have ka := split.left.1
  have kb := split.right.1
  have va := split.left.2.1
  have vb := split.right.2.1
  have ab := split.sum
  have ba := ab.trans (add_comm _ _)
  obtain ⟨kr,nr⟩ := ga.data (kb.image e.continuous)
  obtain ⟨ks,ns⟩ := gb.data (ka.image e'.continuous)
  obtain ⟨leftCentre,rightCentre⟩ := centres_of_expansions hK hL rem sel fact hk af ag ef eg
  obtain ⟨_,⟨_,_,hr,_,er⟩,_⟩ := ga.ends
  obtain ⟨_,⟨_,_,hs,_,es⟩,_⟩ := gb.ends
  have cr := (leftCentre e pa).minimum ga.hits (kb.image e.continuous)
    (vb.linear_image e.toLinearEquiv.toLinearMap) hr er
  have cs := (rightCentre e' pb).minimum gb.hits (ka.image e'.continuous)
    (va.linear_image e'.toLinearEquiv.toLinearMap) hs es
  have cen : HasCentre (U+T) :=
    sum_centre (Fibre.centre_of_map cr) (Fibre.centre_of_map cs)
  obtain ⟨x,mx⟩ := model_at_minimum hK ab kb vb da sw ret pa nr ga
  obtain ⟨y,my⟩ := model_at_minimum hK ba ka va db same ret pb ns gb
  have body : Body (U+T) :=
    (areas_of_expansions hK hL rem fact ef eg).full_models same ka va kb vb mx.toLocatedAt my.toLocatedAt
  obtain ⟨m,bc,sym⟩ := centered_model body cen
  have hull : FourHull ({-m}+(U+T)) := by
    by_contra notHull
    have hw : (m:E) ∈ commonPlane (summand a) (summand b) := by rw [← same]; exact m.property
    have lift : frameFibre e' σ (e' m).2 = m := by
      change σ (e'.symm (0,(e' m).2)) = m
      rw [← (pb _).mpr hw.2,Prod.mk.eta,e'.symm_apply_apply,ret]
    let u := -(e' m).2
    have tr : frameFibre e σ '' R + frameFibre e' σ '' ({u}+S) = {-m}+(U+T) := by
      unfold U T u
      rw [image_add,image_singleton,map_neg,lift,add_left_comm]
    have rule := split_of_two_minima hK fact ba kb vb ka va db da sw dw ret
      ef eg pb pa (isCompact_singleton.add ks)
      ((singleton_nonempty u).add ns) kr nr (gb.shift u) ga
    dsimp only at rule
    rw [tr] at rule
    exact no (rule bc sym notHull)
  obtain ⟨μ,c,sq⟩ := square_of_hull bc dw hull
  have shape : (fun y => μ y - (c+μ m)) '' (U+T) = unitSquare := by
    rw [singleton_add,image_image] at sq
    have ident (x : W) : μ (-m+x)-c = μ x-(c+μ m) := by rw [map_add,map_neg]; abel
    simpa only [ident] using sq
  obtain ⟨left,right⟩ := all_lines_of_expansions hK hL rem sel fact hk af ag ef eg
  have rev : Body (T+U) := by rwa [add_comm]
  have flip : (fun y => μ y - (c+μ m)) '' (T+U) = unitSquare := by rwa [add_comm T U]
  have first := left.fixed_model hK ab ka va kb vb db same dw ret no mx my rev flip
  have second := right.fixed_model hK ba kb vb ka va da sw dw ret no my mx body shape
  rcases adjacent_of_fixed shape first second with edges|edges
  · exact left.not_adjacent hK ab ka va db same dw ret mx my body edges
  · exact right.not_adjacent hK ba kb vb da sw dw ret my mx rev edges

/-- The earlier repeated-shape criterion is recovered by choosing one
opposite pair of copies in each residual family. -/
theorem sixProducts_of_two_shapes (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (sel : Surface.SelectedRates hK hL a b)
    (fact : Factorization K L f g) (hk : StrictMono k) (af : AxisGrowth f k a) (ag : AxisGrowth g k b)
    {p q : E} (ef : UniformExpansion (recentered f p) (horizontal a))
    (eg : UniformExpansion (recentered g q) (horizontal b))
    (pa : ∀ z, (e z).1 = 0 ↔ z ∈ directions (summand a))
    (pb : ∀ z, (e' z).1 = 0 ↔ z ∈ directions (summand b))
    (ga : GenericCopies (e '' summand b) R) (gb : GenericCopies (e' '' summand a) S) :
    SixProducts K L := by
  by_contra fail
  have notPair := mt productPair_iff_sixProducts.mp fail
  have split := (sel.plane eq bad notPair).1
  exact fail (sixProducts_of_paired_minima hK hL eq bad sel fact hk af ag ef eg pa pb
    (ga.paired (split.right.1.image e.continuous)) (gb.paired (split.left.1.image e'.continuous)))

end Matheron.Boundary
