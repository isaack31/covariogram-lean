import AngularGrowth
import MeanFrame
import CapShifts
import ReverseNormals
import ScaledTest
import MinimumContacts

/-! A single normal with a vanishing ratio suffices. The power bound
on balls supplies all scales, so no angular patch, uniform choice of
charts or a second independent axis has to be provided. -/
open Set MeasureTheory Filter Metric Matheron.Boundary Matheron.Surface Matheron.Liu
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

variable {K L : Set E} {D : Set X} {e : Frame} {hd : Body D} {n : X} {b : C(E,ℝ)}

/-- The two bodies may be translated relative to each other to put
their projected supports in the same frame. -/
private theorem test_normal {u a : E} (ck : RealContact K e D hd n)
    (cl : RealContact ((fun x => x-a) '' L) e D hd n) (hL : Body L)
    (axisEq : baseAxis e n = Liu.axis u)
    (growth : LocalGrowth (surface (body hd)) n) (unit : ‖n‖ = 1)
    {δ M : ℝ} {A : SideChart D n δ M} {B : SideChart D (-n) δ M}
    (pd : 0 < δ) (shear : A.chart.q = B.chart.q) (flip : B.chart.e 0 = -A.chart.e 0)
    (ra : RegularPole D A.chart.p n) (ratio : SupportRatio D A.chart.p B.chart.p n 0) :
    TestedAxis K L u := by
  intro w high _ hits
  exfalso
  obtain ⟨U,pu,scale⟩ := growth.scales
  let c : ℝ := 1/513
  have pc : 0 < c := by unfold c; norm_num
  have pos : 0 < (1/8)*min (1/U) c := by positivity
  obtain ⟨R,hr⟩ := exists_gt (max 2 (4*(1+c)/((1/8)*min (1/U) c)))
  have hR := ((le_max_left _ _).trans_lt hr).le
  have gap := (div_lt_iff₀ pos).mp ((le_max_right _ _).trans_lt hr)
  let s (j : ℕ) := Real.log (w j).im
  let h (j : ℕ) := c * Real.exp (-(s j))
  have big : Tendsto s atTop atTop := Real.tendsto_log_atTop.comp high
  have pole : RealPole K ((fun x => x-a) '' L) (fun j => w j • Liu.axis u) D hd n h := by
    refine ⟨e,fun _ => 0,w,c,ck,cl,tendsto_const_nhds,pc,False.elim,?_⟩
    filter_upwards [high.eventually (eventually_gt_atTop (0:ℝ))] with j pj
    have bd := (sector_six ck.body 0 u (w j) (fun _ _ => by simp)
      (by rw [zero_add]; exact (hits j).1)).2
    rw [abs_of_pos pj] at bd
    refine ⟨by rw [axisEq,zero_add],pj,?_,?_⟩ <;> simp only [h,s,Real.exp_neg,Real.exp_log pj,c]
    · field_simp
    field_simp
    linarith
  obtain ⟨j,hj⟩ := (RealPole.nonvanishing pu hR pc pc gap unit pd shear flip ra big
    (.of_forall fun j => ⟨scale R hR (s j),le_rfl,le_rfl⟩) ratio pole).exists
  refine hj ⟨(hits j).1,?_⟩
  change Fibre.laplace _ _ = 0
  rw [Fibre.translate_laplace hL.compact]
  exact mul_eq_zero_of_right _ (hits j).2.1

private theorem pull_axis (e : Frame) (v : X)
    (ker : ∀ x, (e x).1 = 0 ↔ x ∈ directions (summand b)) :
    ∃ u ∈ (directions (summand b))ᗮ, baseAxis e v = Liu.axis u ∧
      ∀ x, ⟪u,x⟫ = ⟪v,(e x).1⟫ := by
  obtain ⟨u,eq⟩ := baseAxis_real e v
  have eval (x : E) : ⟪u,x⟫ = ⟪v,(e x).1⟫ := by
    apply Complex.ofReal_injective
    exact DFunLike.congr_fun eq.symm x
  refine ⟨u,((directions (summand b)).mem_orthogonal' _).mpr ?_,eq,eval⟩
  intro x hx
  rw [eval,(ker x).mpr hx,inner_zero_right]

/-- At zero ratio the opposite supporting point can be a corner.
The first contact and its two real volume limits suffice. -/
theorem direction_of_zero_contact {a : E} (ck : RealContact K e D hd n)
    (cl : RealContact ((fun x => x-a) '' L) e D hd n) (hL : Body L)
    (ker : ∀ x, (e x).1 = 0 ↔ x ∈ directions (summand b))
    (growth : LocalGrowth (surface (body hd)) n) (unit : ‖n‖ = 1)
    (front : ∀ p ∈ D, ⟪n,p⟫ = hd.support 0 n → RegularPole D p n)
    (ratio : ∀ p ∈ D, ⟪n,p⟫ = hd.support 0 n →
      ∀ q ∈ D, ⟪-n,q⟫ = hd.support 0 (-n) → SupportRatio D p q n 0) :
    DirectionTest K L b := by
  obtain ⟨δ,M,pd,charts⟩ := opposite_charts hd
  obtain ⟨A,B,shear,flip,_⟩ := charts n unit
  have fp := (sub_eq_zero.mp ((A.depth A.chart.p).symm.trans (by simp [ArcChart.depth]))).symm
  have fq := (sub_eq_zero.mp ((B.depth B.chart.p).symm.trans (by simp [ArcChart.depth]))).symm
  let F := A.chart.e
  obtain ⟨u,hu,ax,eu⟩ := pull_axis e n ker
  obtain ⟨v,hv,_,ev⟩ := pull_axis e (F 0) ker
  have reg := front _ A.pole fp
  have test := test_normal ck cl hL ax growth unit pd shear flip reg
    (ratio _ A.pole fp _ B.pole fq)
  refine .inr (.inr ⟨u,hu,v,hv,?_,.inr test,.inr ?_⟩)
  · intro i hi
    let d (j : Fin 2) := e.symm (F j,0)
    refine ⟨i (d 1),i (d 0),?_⟩
    ext1 x
    let y := (e x).1
    have split := F.sum_repr' y
    rw [Fin.sum_univ_two] at split
    have mem : x - (⟪F 0,y⟫ • d 0 + ⟪F 1,y⟫ • d 1) ∈ directions (summand b) := by
      apply (ker _).mp
      rw [map_sub,map_add,map_smul,map_smul]
      simp only [d,e.apply_symm_apply]
      exact sub_eq_zero.mpr split.symm
    have z := hi _ mem
    rw [map_sub,sub_eq_zero,map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul] at z
    change i x = i (d 1) * (⟪u,x⟫:ℂ) + i (d 0) * (⟪v,x⟫:ℂ)
    rw [z,eu,ev,show n = F 1 from A.normal.symm]
    unfold y
    ring
  apply trace_of_face (c := ⟪F 0,A.chart.p⟫) ck.body
  intro x hx eq
  have mem : (e x).1 ∈ D := by rw [← ck.proj]; exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have top : ⟪n,(e x).1⟫ = ⟪n,A.chart.p⟫ := by
    apply le_antisymm
    · simpa only [fp,sub_zero] using hd.le_support 0 n mem
    have peak : A.chart.p ∈ Prod.fst '' (e '' K) := ck.proj.ge A.pole
    obtain ⟨_,⟨z,hz,rfl⟩,id⟩ := peak
    rw [← id,← eu,← eu,eq]
    have bound := ck.body.le_support 0 u hz
    rw [sub_zero] at bound
    exact bound
  rw [ev,reg.1 _ mem top]

/-- No hypothesis about the volume of a fibre occurs in this test. -/
def ZeroNormal (hd : Body D) (n : X) : Prop :=
  LocalGrowth (surface (body hd)) n ∧ ‖n‖ = 1 ∧
  ∀ p ∈ D, ⟪n,p⟫ = hd.support 0 n →
    ∀ q ∈ D, ⟪-n,q⟫ = hd.support 0 (-n) → SupportRatio D p q n 0

/-- A normal in the interior of the opposite normal cone gives
ratio zero without estimates on support functions. -/
theorem ratio_of_corner {p q : X} (hd : Body D) (hp : p ∈ D)
    (corner : ∀ᶠ v in 𝓝 n, supportsAt D q (-v)) : SupportRatio D p q n 0 := by
  refine ⟨fun _ h => (lt_asymm h.1 h.2).elim,?_⟩
  intro b hb
  filter_upwards [corner] with v hv
  obtain ⟨z,hz,eq,_⟩ := hd.max_support q (-v)
  have lo := hd.le_support p v hp
  rw [sub_self,inner_zero_right] at lo
  rw [eq,inner_sub_right]
  exact (sub_nonpos.mpr (hv z hz)).trans (mul_nonneg hb.le lo)

private theorem not_sharp {p : X} (hp : p ∈ D)
    (growth : LocalGrowth (surface (body hd)) n) : ¬ sharpContact D p n := by
  rintro ⟨c,pc,cone⟩
  have sub : normalPatch D (ball n c) ⊆ {p} := by
    rintro x ⟨hx,v,hv,_,top⟩
    change x = p
    by_contra ne
    rw [mem_ball,dist_eq_norm] at hv
    have le := ((le_abs_self _).trans (abs_real_inner_le_norm (v-n) (x-p))).trans_lt
      (mul_lt_mul_of_pos_right hv (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))
    rw [inner_sub_left,inner_sub_right v] at le
    linarith only [le,cone x hx,top p hp]
  have zero : surface (body hd) (ball n c) = 0 := by
    rw [surface_length hd isOpen_ball]
    let _ := Measure.nullSingletonClass_hausdorff X (by norm_num : (0 : ℝ) < 1)
    exact measure_mono_null sub (measure_singleton p)
  obtain ⟨_,A,_,bd⟩ := growth.bound
  obtain ⟨_,_,d,_,mass,_⟩ := growth
  have le := bd c pc (max 1 (d/c)) (le_max_left _ _)
  rw [measureReal_def (μ := surface (body hd)) (ball n c),zero,ENNReal.toReal_zero,mul_zero] at le
  exact mass.not_ge ((measureReal_mono (ball_subset_ball
    ((div_le_iff₀ pc).mp (le_max_right (1:ℝ) (d/c))))).trans le)

private theorem regular_front (ck : RealContact K e D hd n)
    (growth : LocalGrowth (surface (body hd)) n) (unit : ‖n‖ = 1)
    (generic : ∀ p ∈ D, supportsAt D p n → regularContact D p n ∨ sharpContact D p n)
    (p : X) (hp : p ∈ D) (top : ⟪n,p⟫ = hd.support 0 n) : RegularPole D p n := by
  have peak : supportsAt D p n := by
    intro x hx
    rw [top]
    have h := hd.le_support 0 n hx
    rw [sub_zero] at h
    exact h
  obtain ⟨a,_,uniq,_⟩ := ck.limit
  refine ⟨fun x hx eq => (uniq x hx (eq.trans top)).trans (uniq p hp top).symm,?_⟩
  intro v hv normal
  obtain ⟨t,_,rfl⟩ := ((generic _ hp peak).resolve_right (not_sharp hp growth)) v hv normal
  rw [mem_sphere_zero_iff_norm,norm_smul,unit,mul_one,Real.norm_eq_abs] at hv
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hv with ht|ht
  · rw [ht,one_smul]
  rw [ht,neg_one_smul] at normal
  obtain ⟨y,hy,eq,_⟩ := hd.max_support 0 (-n)
  have bound := normal y hy
  rw [sub_zero] at eq
  have wide := (middle_chord hd unit).1
  unfold normalWidth at wide
  rw [← eq,inner_neg_left] at bound
  change ⟪n,p⟫ = supportValue D 0 n at top
  linarith

private theorem contact_cast {D' : Set X} {hd' : Body D'} (eq : D' = D)
    (h : RealContact L e D' hd' n) : RealContact L e D hd n := by
  subst D'
  exact h

/-- The good directions need only be nonmeagre. Translate the
second body to align projections before selecting the two contacts. -/
theorem direction_of_zero_normals {P : Set E} (hK : Body K) (hL : Body L)
    (sum : K = P + summand b) (diff : L = P - summand b)
    (ker : ∀ x, (e x).1 = 0 ↔ x ∈ directions (summand b))
    (many : ∃ᶠ r in residual ℝ, ∃ t : ℝ, t ≠ 0 ∧
      ZeroNormal (frame_body e hK) (t • (unit2 0 + r • unit2 1))) :
    DirectionTest K L b := by
  obtain ⟨x,hx⟩ := hK.full.mono interior_subset
  rw [sum] at hx
  obtain ⟨_,_,q,hq,_⟩ := hx
  let L' := (fun z => z - (-(q+q))) '' L
  have shift : L' = L + {q+q} := by
    rw [Set.add_singleton]
    exact image_congr (fun z _ => sub_neg_eq_add _ _)
  have hl : Body L' := shift.symm ▸ SignedCaps.shifted hL _
  have split : L' = -summand b + (P + {q+q}) := by
    rw [shift,diff,sub_eq_add_neg,add_comm P,add_assoc]
  have same (y : E) (hy : y ∈ summand b) : (e y).1 = (e q).1 := by
    have hz := (ker (y-q)).mpr (Submodule.subset_span
      (show y-q ∈ summand b - summand b from ⟨y,hy,q,hq,rfl⟩))
    rw [map_sub,Prod.fst_sub,sub_eq_zero] at hz
    exact hz
  have eq : Prod.fst '' (e '' L') = Prod.fst '' (e '' K) := by
    rw [shift,diff,sum]
    ext z
    constructor
    · rintro ⟨_,⟨_,⟨_,⟨p,hp,y,hy,rfl⟩,_,rfl,rfl⟩,rfl⟩,rfl⟩
      refine ⟨_,⟨_,⟨p,hp,q,hq,rfl⟩,rfl⟩,?_⟩
      simp only [map_add,map_sub,Prod.fst_add,Prod.fst_sub,same y hy]
      abel
    rintro ⟨_,⟨_,⟨p,hp,y,hy,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨_,⟨_,⟨p,hp,q,hq,rfl⟩,_,rfl,rfl⟩,rfl⟩,?_⟩
    simp only [map_add,map_sub,Prod.fst_add,Prod.fst_sub,same y hy]
    abel
  have k := generic_realContact hK (sum.trans (add_comm _ _)) e ker
  have l := generic_realContact hl split e (by rw [Mean.dir_neg]; exact ker)
  obtain ⟨r,⟨t,nt,growth,unit,ratio⟩,ck,cl,generic⟩ :=
    (many.and_eventually (k.and (l.and (generic_contact (Prod.fst '' (e '' K)))))).exists
  have front := regular_front (ck t nt) growth unit (generic t nt)
  exact direction_of_zero_contact (a := -(q+q)) (ck t nt) (contact_cast eq (cl t nt)) hL
    ker growth unit front ratio

/-- Sufficient conditions for both directions in the selected split.
Each frame and each set of slopes can be chosen independently. -/
theorem directions_of_zero_normals {a : C(E,ℝ)} {e' : Frame}
    (hK : Body K) (hL : Body L) (split : AmbiguousSplit K L (summand a) (summand b))
    (ka : ∀ x, (e x).1 = 0 ↔ x ∈ directions (summand a))
    (kb : ∀ x, (e' x).1 = 0 ↔ x ∈ directions (summand b))
    (first : ∃ᶠ r in residual ℝ, ∃ t : ℝ, t ≠ 0 ∧
      ZeroNormal (frame_body e hK) (t • (unit2 0 + r • unit2 1)))
    (second : ∃ᶠ r in residual ℝ, ∃ t : ℝ, t ≠ 0 ∧
      ZeroNormal (frame_body e' hK) (t • (unit2 0 + r • unit2 1))) :
    DirectionTest K (-L) a ∧ DirectionTest K L b :=
  ⟨direction_of_zero_normals hK (reflected_body hL) (split.sum.trans (add_comm _ _))
      (by rw [split.diff,neg_sub]) ka first,
    direction_of_zero_normals hK hL split.sum split.diff kb second⟩

end Matheron.Contact
