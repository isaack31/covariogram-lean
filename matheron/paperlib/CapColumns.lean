import TangentExit
import TangentChords
import EndCoordinates

/-! At an exposed regular pole, the missing columns of a small cap
project into the missing boundary trace in a ball of comparable radius.
The cap itself contains a rectangle of comparable area. -/
open Set Filter Metric Matheron.Boundary
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {D F : Set X} {n : X} {h : ℝ}

def capRadius (hd : Body D) (A : ArcChart) (n : X) (h : ℝ) : ℝ :=
  sSup ((fun x => |A.abscissa x|) '' Caps.cap hd n h)

theorem column_depth (hd : Body D) (A : ArcChart) (axis : A.e 1 = n)
    (hp : A.p ∈ D) (peak : supportsAt D A.p n) (x : X) :
    A.depth x = Caps.depth hd n x := by
  have eq : hd.support 0 n = ⟪n,A.p⟫ := by
    obtain ⟨z,hz,ez,_⟩ := hd.max_support 0 n
    rw [sub_zero] at ez
    refine le_antisymm (ez.trans_le (peak z hz)) ?_
    change _ ≤ supportValue D 0 n
    simpa only [sub_zero] using hd.le_support 0 n hp
  rw [ArcChart.depth,axis,inner_sub_right,Caps.depth,eq]

private theorem pole_in_cap (hd : Body D) (A : ArcChart) (axis : A.e 1 = n)
    (hp : A.p ∈ D) (peak : supportsAt D A.p n) (ph : 0 ≤ h) :
    A.p ∈ Caps.cap hd n h := by
  refine ⟨hp,show Caps.depth hd n A.p ≤ h from ?_⟩
  rw [← column_depth hd A axis hp peak,ArcChart.depth,sub_self,inner_zero_right]
  exact ph

theorem capRadius_bound (hd : Body D) (A : ArcChart) {x : X}
    (hx : x ∈ Caps.cap hd n h) : |A.abscissa x| ≤ capRadius hd A n h := by
  have cf : Continuous (fun z => |A.abscissa z|) := A.continuous_coords.fst.abs
  exact le_csSup ((Caps.compact hd n h).image cf).bddAbove (mem_image_of_mem _ hx)

private theorem radius_attained (hd : Body D) (A : ArcChart) (axis : A.e 1 = n)
    (hp : A.p ∈ D) (peak : supportsAt D A.p n) (ph : 0 ≤ h) :
    ∃ x ∈ Caps.cap hd n h, |A.abscissa x| = capRadius hd A n h := by
  have cf : Continuous (fun z => |A.abscissa z|) := A.continuous_coords.fst.abs
  have ne : (Caps.cap hd n h).Nonempty := ⟨_,pole_in_cap hd A axis hp peak ph⟩
  exact ((Caps.compact hd n h).image cf).sSup_mem (ne.image _)

private theorem radius_zero (hd : Body D) (A : ArcChart) (axis : A.e 1 = n)
    (hp : A.p ∈ D) (peak : supportsAt D A.p n) (reg : RegularPole D A.p n) :
    Tendsto (capRadius hd A n) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [self_mem_nhdsWithin] with h ph
    have mem := pole_in_cap hd A axis hp peak (show 0 < h from ph).le
    exact hl.trans_le ((abs_nonneg _).trans (capRadius_bound hd A mem))
  intro ε he
  let S := D ∩ {x | ε ≤ |A.abscissa x|}
  have small : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Caps.cap hd n h, |A.abscissa x| < ε := by
    by_cases ne : S.Nonempty
    · have cf : Continuous (fun z => |A.abscissa z|) := A.continuous_coords.fst.abs
      have k : IsCompact S := hd.compact.inter_right (isClosed_le continuous_const cf)
      have cd : Continuous A.depth := A.continuous_coords.snd
      obtain ⟨y,hy,lo⟩ := k.exists_isMinOn ne cd.continuousOn
      have pd : 0 < A.depth y := by
        have le : 0 ≤ A.depth y := by
          rw [column_depth hd A axis hp peak]
          exact Caps.depth_nonneg hd n hy.1
        refine le.lt_of_ne ?_
        intro zero
        rw [ArcChart.depth,axis,inner_sub_right] at zero
        have ey : y = A.p := reg.1 y hy.1 (sub_eq_zero.mp zero.symm).symm
        have far : ε ≤ |A.abscissa y| := hy.2
        rw [ey] at far
        exact he.not_ge (by simpa [ArcChart.abscissa,ArcChart.depth] using far)
      filter_upwards [Ioo_mem_nhdsGT pd] with h ph x hx
      by_contra! bad
      have m : A.depth y ≤ A.depth x := lo (show x ∈ S from ⟨hx.1,bad⟩)
      rw [column_depth hd A axis hp peak x] at m
      exact ph.2.not_ge (m.trans hx.2)
    exact Eventually.of_forall fun _ _ hx => lt_of_not_ge (fun bad => ne ⟨_,hx.1,bad⟩)
  filter_upwards [self_mem_nhdsWithin,small] with h ph bound
  obtain ⟨x,hx,eq⟩ := radius_attained hd A axis hp peak (show 0 < h from ph).le
  exact eq ▸ bound x hx

/-- Every fixed inward slope works for all sufficiently small depths. -/
theorem inward_column (hd : Body D) (A : ArcChart) (shear : A.q = 0)
    (axis : A.e 1 = n) (hp : A.p ∈ D) (peak : supportsAt D A.p n)
    (reg : RegularPole D A.p n) (v : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, (v*h,h) ∈ A.coords '' Caps.cap hd n h := by
  let w := v • A.e 0 - A.e 1
  have hw : ⟪n,w⟫ < 0 := by
    rw [← axis]
    simp [w,inner_sub_right,real_inner_smul_right,A.e.inner_eq_ite]
  have unit : ‖n‖ = 1 := axis ▸ A.e.norm_eq_one 1
  have uniq (u : X) (hu : ‖u‖ = 1) (eq : Caps.depth hd u A.p = 0) : u = n := by
    refine reg.2 u (mem_sphere_zero_iff_norm.mpr hu) ?_
    intro x hx
    have le := Caps.depth_nonneg hd u hx
    rw [Caps.depth,sub_eq_zero] at eq
    rw [Caps.depth,sub_nonneg,eq] at le
    exact le
  filter_upwards [Windows.inward hd hp unit uniq hw] with h inside
  have eq : A.coords (A.p + h • w) = (v*h,h) := by
    ext <;> simp [ArcChart.coords,ArcChart.abscissa,ArcChart.depth,shear,w,
      inner_sub_right,real_inner_smul_right,A.e.inner_eq_ite,mul_comm]
  refine ⟨_,⟨inside,show Caps.depth hd n (A.p+h • w) ≤ h from ?_⟩,eq⟩
  rw [← column_depth hd A axis hp peak]
  exact (Prod.mk.inj eq).2.le

private theorem in_vertical {C : Set (ℝ × ℝ)} (cv : Convex ℝ C)
    {u a b z : ℝ} (low : (u,a) ∈ C) (high : (u,b) ∈ C) (hz : z ∈ Icc a b) :
    (u,z) ∈ C := by
  have path : Convex ℝ {y : ℝ | (u,y) ∈ C} := by
    intro x hx y hy s t hs ht eq
    have m := cv hx hy hs ht eq
    change (s*u+t*u,s*x+t*y) ∈ C at m
    rwa [← add_mul,eq,one_mul] at m
  exact path.ordConnected.out low high hz

theorem in_horizontal {C : Set (ℝ × ℝ)} (cv : Convex ℝ C)
    {u a b z : ℝ} (left : (a,z) ∈ C) (right : (b,z) ∈ C)
    (hu : u ∈ Icc (min a b) (max a b)) : (u,z) ∈ C := by
  have path : Convex ℝ {x : ℝ | (x,z) ∈ C} := by
    intro x hx y hy s t hs ht eq
    have m := cv hx hy hs ht eq
    change (s*x+t*y,s*z+t*z) ∈ C at m
    rwa [← add_mul,eq,one_mul] at m
  rw [Icc_min_max] at hu
  exact path.ordConnected.uIcc_subset left right hu

/-- A vertical segment and any point of the cap supply a rectangle.
The maximizing point may lie on either side of the normal. -/
private theorem inner_rectangle {C : Set (ℝ × ℝ)} (cv : Convex ℝ C)
    (top : (0,0) ∈ C) (base : (0,h) ∈ C) {u z : ℝ} (side : (u,z) ∈ C)
    (hz : z ∈ Icc 0 h) :
    ∃ l r : ℝ, r-l = |u|/4 ∧ Icc l r ×ˢ Icc (h/4) (3*h/4) ⊆ C := by
  refine ⟨min 0 (u/4),max 0 (u/4),?_,?_⟩
  · rcases le_total 0 u with hu | hu
    · have p : 0 ≤ u/4 := by linarith
      rw [min_eq_left p,max_eq_right p,sub_zero,abs_of_nonneg hu]
    have m : u/4 ≤ 0 := by linarith
    rw [min_eq_right m,max_eq_left m,zero_sub,abs_of_nonpos hu,neg_div]
  rintro ⟨x,v⟩ ⟨hx,hv⟩
  change v ∈ Icc (h/4) (3*h/4) at hv
  have ph := hz.1.trans hz.2
  have left : (0,v) ∈ C := in_vertical cv top base
    ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have mid : (0,(4*v-z)/3) ∈ C := in_vertical cv top base
    ⟨by linarith [hv.1,hz.2],by linarith [hv.2,hz.1]⟩
  have right : (u/4,v) ∈ C := by
    have m := cv side mid (show (0:ℝ) ≤ 1/4 by norm_num)
      (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num)
    have e : (1/4:ℝ) • (u,z) + (3/4:ℝ) • ((0:ℝ),(4*v-z)/3) = (u/4,v) := by
      ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
    exact e ▸ m
  exact in_horizontal cv left right hx

/-- Minimize depth on the line through y. Only compactness is needed. -/
private theorem first_in_column (hd : Body D) (A : ArcChart) (shear : A.q = 0)
    {y : X} (hy : y ∈ D) :
    ∃ x ∈ D, x ∈ frontier D ∧ A.abscissa x = A.abscissa y ∧ A.depth x ≤ A.depth y := by
  let S := D ∩ {x | A.abscissa x = A.abscissa y}
  have k : IsCompact S := hd.compact.inter_right (isClosed_eq A.continuous_coords.fst continuous_const)
  have mem : y ∈ S := ⟨hy,rfl⟩
  obtain ⟨x,hx,lo⟩ := k.exists_isMinOn ⟨y,mem⟩ A.continuous_coords.snd.continuousOn
  refine ⟨x,hx.1,?_,hx.2,lo mem⟩
  rw [hd.compact.isClosed.frontier_eq]
  refine ⟨hx.1,?_⟩
  intro inside
  have near : Tendsto (fun t : ℝ => x + t • A.e 1) (𝓝[>] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x+t • A.e 1) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,pt,ht⟩ := (pos.and (near.eventually (mem_interior_iff_mem_nhds.mp inside))).exists
  have eq : A.abscissa (x+t • A.e 1) = A.abscissa x := by
    simp [ArcChart.abscissa,shear,inner_sub_right,inner_add_right,real_inner_smul_right,A.e.inner_eq_ite]
  have m : A.depth x ≤ A.depth (x+t • A.e 1) :=
    lo (show x+t • A.e 1 ∈ S from ⟨ht,eq.trans hx.2⟩)
  simp only [ArcChart.depth,inner_sub_right,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,A.e.norm_eq_one,one_pow,mul_one] at m
  linarith

private theorem column_ball (hd : Body D) (A : ArcChart) (shear : A.q = 0)
    (axis : A.e 1 = n) (hp : A.p ∈ D) (peak : supportsAt D A.p n)
    (large : h ≤ capRadius hd A n h) {x : X} (hx : x ∈ Caps.cap hd n h) :
    x ∈ closedBall A.p (2 * capRadius hd A n h) := by
  let r := capRadius hd A n h
  have ab : |A.abscissa x| ≤ r := capRadius_bound hd A hx
  have dp : 0 ≤ A.depth x := by
    rw [column_depth hd A axis hp peak]
    exact Caps.depth_nonneg hd n hx.1
  have dz : A.depth x ≤ r := by
    rw [column_depth hd A axis hp peak]
    exact le_trans hx.2 large
  have pr : 0 ≤ r := dp.trans dz
  have aa := (sq_le_sq₀ (abs_nonneg _) pr).mpr ab
  rw [sq_abs] at aa
  have zz := (sq_le_sq₀ dp pr).mpr dz
  have rel := A.dist_sq x A.p
  have zero : A.depth A.p = 0 := by simp [ArcChart.depth]
  have orig : A.abscissa A.p = 0 := by simp [ArcChart.abscissa,zero]
  simp only [orig,zero,shear,zero_mul,sub_zero] at rel
  rw [mem_closedBall]
  change dist x A.p ≤ 2*r
  apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ 2*r)).mp
  nlinarith only [aa,zz,rel,sq_nonneg r]

theorem cap_columns (hd : Body D) (A : ArcChart) (shear : A.q = 0)
    (axis : A.e 1 = n) (hp : A.p ∈ D) (peak : supportsAt D A.p n)
    (reg : RegularPole D A.p n) (cv : Convex ℝ F)
    (rect : ∃ d > (0:ℝ), ∃ η > (0:ℝ), ∀ u : ℝ, |u| ≤ η → (u,d) ∈ A.coords '' F) :
    Tendsto (capRadius hd A n) (𝓝[>] 0) (𝓝[>] 0) ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ capRadius hd A n h ∧
        (∀ x ∈ Caps.cap hd n h, |A.abscissa x| ≤ capRadius hd A n h) ∧
        (A.abscissa '' (Caps.cap hd n h \ F) ⊆
          A.abscissa '' ((frontier D \ F) ∩ closedBall A.p (2 * capRadius hd A n h))) ∧
        ∃ l u : ℝ, u-l = capRadius hd A n h / 4 ∧
          Icc l u ×ˢ Icc (h/4) (3*h/4) ⊆ A.coords '' Caps.cap hd n h := by
  obtain ⟨d,pd,η,pη,strip⟩ := rect
  have lim := radius_zero hd A axis hp peak reg
  have pos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have large : ∀ᶠ h : ℝ in 𝓝[>] 0, h ≤ capRadius hd A n h := by
    filter_upwards [pos,inward_column hd A shear axis hp peak reg 1] with h ph hit
    obtain ⟨x,hx,eq⟩ := hit
    have ab : A.abscissa x = 1*h := (Prod.mk.inj eq).1
    simpa [ab,abs_of_pos ph] using capRadius_bound hd A hx
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨lim,(pos.and large).mono fun _ m => m.1.trans_le m.2⟩,?_⟩
  filter_upwards [large,Ioo_mem_nhdsGT pd,lim.eventually (gt_mem_nhds pη),
    inward_column hd A shear axis hp peak reg 0] with h big hd' thin middle
  have ph : 0 < h := hd'.1
  refine ⟨big,fun _ hx => capRadius_bound hd A hx,?_,?_⟩
  · rintro _ ⟨y,⟨hy,out⟩,rfl⟩
    obtain ⟨x,hx,fr,ab,lo⟩ := first_in_column hd A shear hy.1
    have depth_y : A.depth y ≤ h := by rw [column_depth hd A axis hp peak]; exact hy.2
    have cx : x ∈ Caps.cap hd n h := by
      refine ⟨hx,show Caps.depth hd n x ≤ h from ?_⟩
      rw [← column_depth hd A axis hp peak]
      exact lo.trans depth_y
    refine ⟨x,⟨⟨fr,?_⟩,column_ball hd A shear axis hp peak big cx⟩,ab⟩
    intro xf
    have bottom : (A.abscissa y,d) ∈ A.coords '' F :=
      strip _ ((capRadius_bound hd A hy).trans thin.le)
    have top : (A.abscissa y,A.depth x) ∈ A.coords '' F := ⟨x,xf,by rw [ArcChart.coords,ab]⟩
    have mem : A.coords y ∈ A.coords '' F :=
      in_vertical (A.image_convex cv) top bottom ⟨lo,depth_y.trans hd'.2.le⟩
    obtain ⟨z,hz,ez⟩ := mem
    exact out (A.coords_injective ez ▸ hz)
  obtain ⟨x,hx,eq⟩ := radius_attained hd A axis hp peak ph.le
  have top : (0,0) ∈ A.coords '' Caps.cap hd n h :=
    ⟨_,pole_in_cap hd A axis hp peak ph.le,A.origin⟩
  rw [zero_mul] at middle
  have side : (A.abscissa x,A.depth x) ∈ A.coords '' Caps.cap hd n h := ⟨x,hx,rfl⟩
  have hz : A.depth x ∈ Icc 0 h := by
    rw [column_depth hd A axis hp peak]
    exact ⟨Caps.depth_nonneg hd n hx.1,hx.2⟩
  rw [← eq]
  exact inner_rectangle (A.image_convex (Caps.cap_body hd n ph).convex) top middle side hz

end Matheron.Contact.Facet
