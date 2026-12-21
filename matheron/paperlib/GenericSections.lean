import SectionTracking
import GenericVolume

/-! A residual set of slopes tracks the whole section, including points
and segments. At a corner use radial limits. At regular contacts test
the projections of the intersections with a countable base of balls. -/

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)

open Matheron.Boundary
variable {I : Set (X × X)} {u : X}

open Metric TopologicalSpace Matheron.Liu

variable {x : X} {r : ℝ}

private def window (I : Set (X × X)) (a : X) (r : ℝ) :=
  Prod.fst '' (I ∩ (Prod.snd ⁻¹' closedBall a r))

private theorem window_iff (a : X) (r : ℝ) :
    x ∈ window I a r ↔ ∃ z ∈ sliceAt I x, dist z a ≤ r := by
  constructor
  · rintro ⟨⟨b,z⟩,⟨h,m⟩,rfl⟩
    exact ⟨z,h,mem_closedBall.mp m⟩
  rintro ⟨z,h,m⟩
  exact ⟨(x,z),⟨h,mem_closedBall.mpr m⟩,rfl⟩

private theorem window_compact (k : IsCompact I) (a : X) (r : ℝ) :
    IsCompact (window I a r) :=
  (k.inter_right (isClosed_closedBall.preimage continuous_snd)).image continuous_fst

private theorem window_convex (v : Convex ℝ I) (a : X) (r : ℝ) :
    Convex ℝ (window I a r) :=
  (v.inter ((convex_closedBall a r).linear_preimage (LinearMap.snd ℝ X X))).linear_image
    (LinearMap.fst ℝ X X)

/-- Every feasible ray eventually meets every open window containing
a member of the initial section. -/
private theorem window_ray (v : Convex ℝ I) {a z y : X} (hz : z ∈ sliceAt I x)
    (lt : dist z a < r) (hy : y ∈ base I) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (1-t) • x + t • y ∈ window I a r := by
  obtain ⟨⟨b,w⟩,m,rfl⟩ := hy
  have lim : Tendsto (fun t : ℝ => (1-t) • z + t • w) (𝓝[>] 0) (𝓝 z) := by
    simpa using (show Continuous (fun t : ℝ => (1-t) • z + t • w) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have sm : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [pos,sm,lim.eventually (isOpen_ball.mem_nhds (mem_ball.mpr lt))] with t pt st mt
  exact (window_iff _ _).mpr ⟨_,v (show (x,z) ∈ I from hz) m
    (sub_nonneg.mpr st.le) pt.le (sub_add_cancel _ _),(mem_ball.mp mt).le⟩

private theorem window_normal (v : Convex ℝ I) {a z : X} (hz : z ∈ sliceAt I x)
    (lt : dist z a < r) (sup : supportsAt (window I a r) x u) : supportsAt (base I) x u := by
  intro y hy
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,pt,mem⟩ := (pos.and (window_ray v hz lt hy)).exists
  have h := sup _ mem
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right] at h
  apply le_of_mul_le_mul_left _ pt
  linarith only [h]

private theorem outer (k : IsCompact I) (x : X) (pr : 0 < r) :
    ∃ U ∈ 𝓝 x, IsOpen U ∧ ∀ y ∈ U, ∀ b ∈ sliceAt I y, ∃ a ∈ sliceAt I x, dist b a < r := by
  let V := ⋃ a ∈ sliceAt I x, ball a r
  have op : IsOpen V := isOpen_biUnion (fun _ _ => isOpen_ball)
  let W := Prod.fst '' (I ∩ Prod.snd ⁻¹' Vᶜ)
  have ko : IsOpen Wᶜ :=
    ((k.inter_right (op.isClosed_compl.preimage continuous_snd)).image continuous_fst).isClosed.isOpen_compl
  refine ⟨Wᶜ,ko.mem_nhds ?_,ko,fun y hy b hb => ?_⟩
  · rintro ⟨⟨y,z⟩,⟨hz,hv⟩,rfl⟩
    exact hv (mem_iUnion₂.mpr ⟨z,hz,mem_ball_self pr⟩)
  have mem : b ∈ V := by_contra (fun no => hy ⟨(y,b),⟨hb,no⟩,rfl⟩)
  obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp mem
  exact ⟨a,ha,mem_ball.mp h⟩

/-- A finite collection of closed windows and one open condition suffice
to force Hausdorff closeness. The windows are chosen from a countable list. -/
private theorem tests (k : IsCompact I) (x : X) (pr : 0 < r) :
    ∃ (U : Set X) (F : Set (ℕ × ℚ)), U ∈ 𝓝 x ∧ IsOpen U ∧ F.Finite ∧
      (∀ i ∈ F, ∃ z ∈ sliceAt I x, dist z (denseSeq X i.1) < (i.2:ℝ)) ∧
      ∀ y ∈ U, (∀ i ∈ F, y ∈ window I (denseSeq X i.1) i.2) →
        Close (sliceAt I y) (sliceAt I x) r := by
  obtain ⟨U,hU,oU,up⟩ := outer k x pr
  obtain ⟨q,pq,qr⟩ := exists_rat_btwn (show (0:ℝ) < r/4 by positivity)
  obtain ⟨S,sub,fin,cov⟩ := (sliceAt_compact k x).finite_cover_balls (half_pos pr)
  choose n hn using fun z : X => (denseRange_denseSeq X).exists_dist_lt z pq
  refine ⟨U,(fun a => (n a,q)) '' S,hU,oU,fin.image _,?_,fun y hy hits => ⟨up y hy,?_⟩⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,sub hz,hn z⟩
  intro b hb
  obtain ⟨z,hz,near⟩ := mem_iUnion₂.mp (cov hb)
  obtain ⟨a,ha,le⟩ := (window_iff _ _).mp (hits _ ⟨z,hz,rfl⟩)
  refine ⟨a,ha,(dist_triangle b z a).trans_lt ?_⟩
  have za := dist_triangle z (denseSeq X (n z)) a
  rw [dist_comm (denseSeq X (n z)) a] at za
  change dist a (denseSeq X (n z)) ≤ (q:ℝ) at le
  linarith only [za,le,hn z,qr,mem_ball.mp near]

private theorem at_corner (k : IsCompact I) (v : Convex ℝ I) (d : Body (base I))
    (hx : x ∈ base I) (sharp : sharpContact (base I) x u) : Tracks I u (sliceAt I x) := by
  intro r pr
  obtain ⟨U,F,hU,oU,fin,meets,close⟩ := tests k x pr
  let W := fun i : ℕ × ℚ => window I (denseSeq X i.1) i.2
  let S := U ∩ ⋂ i ∈ F, W i
  have ms : MeasurableSet S := oU.measurableSet.inter
    (isClosed_biInter fun i _ => (window_compact k _ _).isClosed).measurableSet
  let f := Sᶜ.indicator (fun _ => (1:ℝ))
  have hi : IntegrableOn f (base I) :=
    ((continuous_const (y := (1:ℝ))).continuousOn.integrableOn_compact d.compact).indicator ms.compl
  refine ⟨f,⟨hi,?_⟩,fun y _ => indicator_nonneg (fun _ _ => zero_le_one) _,fun y _ lt => ?_⟩
  · refine sharp_tilted_limit d hx sharp hi (M := 1) (fun y _ => ?_) (fun z => ?_)
    · by_cases mem : y ∈ S <;> simp [f,mem]
    refine (tendsto_const_nhds (x := (0:ℝ))).congr' ?_
    have lim : Tendsto (fun t : ℝ => x + t⁻¹ • z) atTop (𝓝 x) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const z |>.const_add x
    by_cases hit : ∃ s : ℝ, 0 < s ∧ x + s • z ∈ base I
    · obtain ⟨s,ps,mem⟩ := hit
      have frac : Tendsto (fun t : ℝ => t⁻¹ / s) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
        · simpa only [zero_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).div_const s
        filter_upwards [eventually_gt_atTop (0:ℝ)] with t pt
        exact div_pos (inv_pos.mpr pt) ps
      have windows : ∀ᶠ t : ℝ in atTop, ∀ i ∈ F, x + t⁻¹ • z ∈ W i := by
        refine fin.eventually_all.mpr fun i hi => ?_
        obtain ⟨a,ha,lt⟩ := meets i hi
        filter_upwards [frac.eventually (window_ray v ha lt mem)] with t ht
        rw [smul_add,← add_assoc,← add_smul,sub_add_cancel,one_smul,smul_smul,
          div_mul_cancel₀ _ ps.ne'] at ht
        exact ht
      filter_upwards [lim.eventually hU,windows] with t near test
      have yes : x + t⁻¹ • z ∈ S := ⟨near,mem_iInter₂.mpr test⟩
      by_cases h : x + t⁻¹ • z ∈ base I
      · rw [indicator_of_mem h,show f _ = 0 from indicator_of_notMem
          (show x + t⁻¹ • z ∉ Sᶜ from not_not.mpr yes) _,sub_zero,mul_zero]
      rw [indicator_of_notMem h,mul_zero]
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have no : x + t⁻¹ • z ∉ base I := fun m => hit ⟨_,inv_pos.mpr ht,m⟩
    rw [indicator_of_notMem no,mul_zero]
  · have yes : y ∈ S := by_contra (fun no => lt.ne (indicator_of_mem (show y ∈ Sᶜ from no) _))
    exact close y yes.1 (mem_iInter₂.mp yes.2)

/-- Both orientations of a generic ray track the full exposed section.
The exceptional set is meagre, without a claim about its measure. -/
theorem generic_tracks (k : IsCompact I) (v : Convex ℝ I) (d : Body (base I)) :
    ∀ᶠ t in residual ℝ, ∀ b : ℝ, b ≠ 0 →
      let u := b • (unit2 0 + t • unit2 1)
      ∃ x ∈ base I, supportsAt (base I) x u ∧
        (∀ y ∈ base I, ⟪u,y⟫ = d.support 0 u → y = x) ∧ Tracks I u (sliceAt I x) := by
  have all : ∀ᶠ t in residual ℝ, ∀ i : ℕ × ℚ, ∀ b : ℝ, b ≠ 0 →
      let L := window I (denseSeq X i.1) i.2
      hitsLevel (base I) L (b • (unit2 0 + t • unit2 1)) →
      ∀ᶠ u in 𝓝 (b • (unit2 0 + t • unit2 1)), hitsLevel (base I) L u :=
    eventually_countable_forall.mpr fun _ => generic_level _ (window_compact k _ _)
  filter_upwards [generic_exposed d,generic_contact (base I),all] with t ex dich good b nb u
  obtain ⟨x,hx,sup,face⟩ := ex b nb
  refine ⟨x,hx,sup,face,?_⟩
  rcases dich b nb x hx sup with reg|sharp
  · refine tracks_of_exposed d face fun r pr => ?_
    obtain ⟨U,F,hU,_,fin,meets,close⟩ := tests k x pr
    have near : ∀ᶠ y in 𝓝[base I] x, ∀ i ∈ F, y ∈ window I (denseSeq X i.1) i.2 := by
      refine fin.eventually_all.mpr fun i hi => ?_
      obtain ⟨z,hz,lt⟩ := meets i hi
      have mem := (window_iff (I := I) (x := x) (denseSeq X i.1) (i.2:ℝ)).mpr ⟨z,hz,lt.le⟩
      have loc := local_level (D := base I) (window_compact k _ _) (window_convex v _ _)
        mem (fun w hw h => by
          have norm := window_normal v hz lt h
          obtain ⟨a,na,e⟩ := reg w hw norm
          rw [← mul_smul] at e
          subst w
          exact good i _ (mul_ne_zero na nb) ⟨x,mem,norm⟩)
      filter_upwards [loc.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y h hy
      exact h hy
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU,near] with y hy h
    exact close y hy h
  · exact at_corner k v d hx sharp

end Matheron.DoubleTilt
