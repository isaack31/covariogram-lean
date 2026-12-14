import Mathlib.Analysis.Convex.Measure
import ConeRegular
import CapMass
import CapSelection

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.Caps
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E}

section

/-- A contrast has origin at the radial centre. Its scale is fixed by
the actual cap, which need not have comparable widths in all directions. -/
def contrast (c ξ x : E) := ⟪ξ,x-c⟫

def Polar (C : Set E) (c ξ : E) : Prop := ∀ x ∈ C, |contrast c ξ x| ≤ 1

theorem contrast_affine (c p x y : E) {a b : ℝ} (eq : a+b=1) :
    contrast c p (a • x + b • y) = a * contrast c p x + b * contrast c p y := by
  have l : a • x + b • y - c = a • (x-c) + b • (y-c) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,eq,one_smul]
  unfold contrast
  rw [l,inner_add_right,real_inner_smul_right,real_inner_smul_right]

theorem centre_bounds (hK : Body K) {c : E} (hc : c ∈ interior K) :
    ∃ m R : ℝ, 0 < m ∧ 0 < R ∧ (∀ x ∈ K, ‖x-c‖ ≤ R) ∧
      ∀ u : E, ‖u‖ = 1 → m ≤ depth hK u c ∧ depth hK u c ≤ R := by
  obtain ⟨m,hm,ball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨r,h⟩ := hK.compact.exists_bound_of_continuousOn
    (continuous_id.sub (continuous_const (y := c))).continuousOn
  have b (x) (hx : x ∈ K) : ‖x-c‖ ≤ |r|+1 :=
    (h x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨m,|r|+1,hm,by positivity,b,fun u hu => ⟨?_,?_⟩⟩
  · exact (hK.inball_support hm.le ball hu).trans_eq (hK.support_recenter c u)
  · obtain ⟨x,hx,e,_⟩ := hK.max_support 0 u
    rw [sub_zero] at e
    rw [depth,show hK.support 0 u = ⟪u,x⟫ from e,← inner_sub_right]
    exact (real_inner_le_norm u (x-c)).trans (by rw [hu,one_mul]; exact b x hx)

variable [FiniteDimensional ℝ E] {hK : Body K}

/-- Every frequency in the polar of the centred cap is little-o of
the radial frequency, uniformly over a compact patch of regular points. -/
theorem Patch.small_slope (P : Patch hK) {c : E} (hc : c ∈ interior K)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ P.graph, ∀ ξ : E, Polar (cap hK a.2 t) c ξ →
      t * ‖ξ‖ < ε := by
  obtain ⟨m,R,hm,hr,rx,d⟩ := centre_bounds hK hc
  let A := 4/ε
  have ha : 0 < A := by unfold A; positivity
  let L := (1+A)/m
  have hl : 0 < L := by unfold L; positivity
  filter_upwards [P.enter (A+L*R),self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (inv_pos.mpr hl))] with t ent ht small
  change 0 < t at ht
  change t < L⁻¹ at small
  intro a ma ξ pol
  by_cases z : ξ = 0
  · simpa [z] using he
  let e := ‖ξ‖⁻¹ • ξ
  have un : ‖e‖ = 1 := norm_smul_inv_norm z
  have ux : ⟪ξ,e⟫ = ‖ξ‖ := by
    unfold e
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr z)]
  let H := depth hK a.2 c
  have low : m ≤ H := (d _ (P.unit a ma)).1
  have pos := hm.trans_le low
  let l := (1+A*⟪a.2,e⟫)/H
  have lb : |l| ≤ L := by
    have q := abs_real_inner_le_norm a.2 e
    rw [P.unit a ma,un,one_mul] at q
    unfold l L
    rw [abs_div,abs_of_pos pos]
    refine (div_le_div_of_nonneg_right ?_ pos.le).trans (div_le_div_of_nonneg_left (by positivity) hm low)
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_mul,abs_of_pos ha]
    exact add_le_add le_rfl (mul_le_of_le_one_right ha.le q)
  let w := A • e - l • (a.1-c)
  have dot : ⟪a.2,w⟫ = -1 := by
    have h : ⟪a.2,a.1-c⟫ = H := by
      rw [inner_sub_right]
      have g := P.support a ma
      unfold H depth
      rw [← sub_eq_zero.mp g]
    unfold w
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right _ _ l,h,
      show l * H = 1+A*⟪a.2,e⟫ from div_mul_cancel₀ _ pos.ne']
    ring
  have wb : ‖w‖ ≤ A+L*R := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,un,mul_one,norm_smul,Real.norm_eq_abs,abs_of_pos ha,Real.norm_eq_abs]
    exact add_le_add le_rfl (mul_le_mul lb (rx _ (P.inside a ma)) (norm_nonneg _) hl.le)
  have b := pol _ (show a.1 + t • w ∈ cap hK a.2 t from
    ⟨ent a ma w wb dot,by
      change depth hK a.2 _ ≤ t
      have g := P.support a ma
      unfold depth at g ⊢
      rw [inner_add_right,real_inner_smul_right,dot]; linarith⟩)
  have p := pol a.1 ⟨P.inside a ma,(P.support a ma).le.trans ht.le⟩
  unfold contrast at b p
  rw [add_sub_right_comm,inner_add_right,real_inner_smul_right] at b
  have k : t * ⟪ξ,w⟫ ≤ 2 := by linarith [(abs_le.mp p).1,(abs_le.mp b).2]
  unfold w at k
  rw [inner_sub_right,real_inner_smul_right,ux,real_inner_smul_right] at k
  have j : l * ⟪ξ,a.1-c⟫ ≤ L :=
    (le_abs_self _).trans (by rw [abs_mul]; exact
      (mul_le_of_le_one_right (abs_nonneg _) p).trans lb)
  have s : t * L < 1 := (lt_div_iff₀ hl).mp (by rwa [one_div])
  apply lt_of_mul_lt_mul_left _ ha.le
  rw [show A*ε = 4 from div_mul_cancel₀ _ he.ne']
  linarith only [s,k,mul_le_mul_of_nonneg_left j ht.le]

end

section

/-- A form normalized on the cap grows at most linearly in the
rescaled depth on the entire body. -/
theorem Polar.growth {hK : Body K} {u c ξ x : E} {t : ℝ} (ht : 0 < t)
    (h : Polar (cap hK u t⁻¹) c ξ) (hx : x ∈ K) :
    |contrast c ξ x| ≤ 1 + 2 * (t * depth hK u x) := by
  obtain ⟨p,hp,e,_⟩ := hK.max_support 0 u
  rw [sub_zero] at e
  have hp0 : depth hK u p = 0 := sub_eq_zero.mpr e
  let d := t * depth hK u x
  have hd : 0 ≤ d := mul_nonneg ht.le (depth_nonneg hK u hx)
  let a := (1+d)⁻¹
  have pa : 0 < a := by unfold a; positivity
  have ad : a * (1+d) = 1 := inv_mul_cancel₀ (by positivity)
  have pd : 0 ≤ a*d := mul_nonneg pa.le hd
  have eq : a + a*d = 1 := by linarith
  have y : a • x + (a*d) • p ∈ cap hK u t⁻¹ := by
    refine ⟨hK.convex hx hp pa.le pd eq,?_⟩
    change depth hK _ _ ≤ _
    rw [depth_affine _ _ _ _ _ _ eq,hp0,mul_zero,add_zero,← one_div,le_div_iff₀ ht]
    unfold d at eq
    linarith
  have f := h _ y
  have g := h p ⟨hp,by change depth hK u p ≤ _;rw [hp0]; positivity⟩
  rw [contrast_affine _ _ _ _ eq] at f
  apply le_of_mul_le_mul_left _ pa
  change a * _ ≤ a * (1 + 2*d)
  have w := mul_le_mul_of_nonneg_left (abs_le.mp g).1 pd
  have z := mul_le_mul_of_nonneg_left (abs_le.mp g).2 pd
  rw [← abs_of_pos pa,← abs_mul,abs_of_pos pa]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp f).1], by linarith [(abs_le.mp f).2]⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- At every fixed rate, the exponential mass is at most a constant
times the volume of the cap of inverse-frequency depth. -/
theorem exponential_mass (hK : Body K) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E, ∀ t : ℝ, 0 < t →
      (∫ x in K, Real.exp (-a * (t * depth hK u x))) ≤ C * volume.real (cap hK u t⁻¹) := by
  let n := Module.finrank ℝ E
  let m := (2:ℝ) * 2^n
  let b := max 1 (2 * Real.log m / a)
  have l : 1 ≤ b := le_max_left _ _
  have p := zero_lt_one.trans_le l
  refine ⟨2*b^n,by positivity,fun u t ht => ?_⟩
  have k : m ≤ Real.exp (a*t/2 * (b*t⁻¹)) := by
    rw [show a*t/2 * (b*t⁻¹) = b*a/2 by field_simp]
    have pm : 0 < m := by unfold m; positivity
    rw [← Real.log_le_iff_le_exp pm]
    linarith only [(div_le_iff₀ ha).mp (show 2 * Real.log m / a ≤ b from le_max_right _ _)]
  have g := mass hK u (by positivity : 0 ≤ a*t/2) k
  rw [show 2 * (a*t/2) = a*t by ring] at g
  simp only [kernel,neg_mul, mul_assoc] at g
  simp only [neg_mul]
  rw [mul_assoc]
  exact g.trans (mul_le_mul_of_nonneg_left (growth hK u t⁻¹ l) (by norm_num))

end

section

private theorem polar_bound (hK : Body K) (c : E) :
    Bornology.IsBounded {ξ : E | Polar K c ξ} := by
  obtain ⟨p,hp⟩ := hK.full
  obtain ⟨m,hm,ball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  refine (isBounded_iff_subset_closedBall 0).mpr ⟨2/m,fun ξ hξ => ?_⟩
  rw [mem_closedBall,dist_zero_right,le_div_iff₀ hm]
  by_cases z : ξ = 0
  · simp [z]
  obtain ⟨x,hx,eq,_⟩ := hK.max_support p (‖ξ‖⁻¹ • ξ)
  have low := (hK.inball_support hm.le ball (u := ‖ξ‖⁻¹ • ξ) (norm_smul_inv_norm z)).trans_eq eq
  rw [real_inner_smul_left,le_inv_mul_iff₀ (norm_pos_iff.mpr z),inner_sub_right] at low
  have a := (abs_le.mp (hξ _ hx)).2
  have b := (abs_le.mp (hξ _ (interior_subset hp))).1
  simp only [contrast,inner_sub_right] at a b
  linarith only [a,b,low]

variable [FiniteDimensional ℝ E]

theorem polar_body (hK : Body K) (c : E) : Body {ξ : E | Polar K c ξ} := by
  refine ⟨?_,?_,?_⟩
  · intro p hp q hq a b ha hb e x hx
    rw [contrast,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    exact (add_le_add (mul_le_of_le_one_right ha (hp x hx))
      (mul_le_of_le_one_right hb (hq x hx))).trans_eq e
  · refine isCompact_of_isClosed_isBounded ?_ (polar_bound hK c)
    rw [show {ξ : E | Polar K c ξ} = ⋂ x ∈ K, {ξ : E | |contrast c ξ x| ≤ 1} by
      ext ξ; simp [Polar]]
    exact isClosed_biInter fun x _ => isClosed_le (by unfold contrast;fun_prop) continuous_const
  · obtain ⟨R,b⟩ := hK.compact.exists_bound_of_continuousOn
      (continuous_id.sub (continuous_const (y := c))).continuousOn
    let r := |R|+1
    have pr : 0 < r := by unfold r; positivity
    refine ⟨0,mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
      ⟨r⁻¹, inv_pos.mpr pr,fun ξ hξ x hx => ?_⟩)⟩
    rw [mem_ball,dist_zero_right] at hξ
    have l : ‖x-c‖ ≤ r := (b x hx).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one))
    exact (abs_real_inner_le_norm ξ (x-c)).trans
      ((mul_le_mul hξ.le l (norm_nonneg _) (inv_pos.mpr pr).le).trans_eq (inv_mul_cancel₀ pr.ne'))

variable [MeasurableSpace E] [BorelSpace E]

/-- A net for a finite set of normalized affine forms. The number of
forms required depends on dimension and accuracy alone. -/
theorem polar_net {δ : ℝ} (hd : 0 < δ) :
    ∃ k : ℕ, ∀ C : Set E, Body C → ∀ c : E, ∀ s : Finset E, (∀ ξ ∈ s, Polar C c ξ) →
      ∃ l : Finset E, l ⊆ s ∧ l.card ≤ k ∧ ∀ ξ ∈ s, ∃ v ∈ l,
        ∀ x ∈ C, |contrast c ξ x - contrast c v x| ≤ δ := by
  let a := δ/(δ+2)
  have ha : 0 < a := by unfold a; positivity
  have pa : 0 < 1-a := sub_pos.mpr ((div_lt_one (by positivity : 0 < δ+2)).mpr (by linarith))
  have da : (1-a)*δ = 2*a := by unfold a; field_simp;ring
  let n := Module.finrank ℝ E
  obtain ⟨k,hk⟩ := exists_nat_gt ((a^n)⁻¹)
  refine ⟨k,fun C hC c s hs => ?_⟩
  let B := {ξ : E | Polar C c ξ}
  have hB := polar_body hC c
  let D := fun v => shrink v a B
  obtain ⟨l,sub,dis,cov⟩ := select_disjoint s D
  refine ⟨l,sub,?_,fun ξ hξ => ?_⟩
  · have j (v : E) : IsCompact (D v) := shrink_compact hB.compact _ _
    have m : (⋃ v ∈ l, D v) ⊆ B := by
      intro y hy
      obtain ⟨v,hv,_,⟨z,hz,rfl⟩,rfl⟩ := mem_iUnion₂.mp hy
      exact hB.convex (hs v (sub hv)) hz pa.le ha.le (sub_add_cancel _ _)
    have e := measureReal_mono (μ := volume) m hB.compact.measure_lt_top.ne
    rw [measureReal_biUnion_finset dis (fun v _ => (j v).measurableSet)
      (fun v _ => (j v).measure_lt_top.ne)] at e
    simp only [D,shrink_vol _ ha.le,Finset.sum_const,nsmul_eq_mul,← mul_assoc] at e
    have vb : 0 < volume.real B :=
      ENNReal.toReal_pos (positive hB) hB.compact.measure_lt_top.ne
    have v := le_of_mul_le_mul_right (e.trans_eq (one_mul _).symm) vb
    have f : (l.card:ℝ) ≤ (a^n)⁻¹ := by
      rw [← one_div,le_div_iff₀ (pow_pos ha _)]
      exact v
    exact_mod_cast f.trans hk.le
  · rcases cov ξ hξ with h|⟨v,hv,y,⟨_,⟨p,hp,rfl⟩,e⟩,⟨_,⟨q,hq,rfl⟩,rfl⟩⟩
    · exact ⟨ξ,h,fun x _ => by simpa using hd.le⟩
    refine ⟨v,hv,fun x hx => ?_⟩
    change (1-a) • ξ + a • p = (1-a) • v + a • q at e
    have eq := congrArg (fun z => ⟪z,x-c⟫) e
    simp only [inner_add_left,real_inner_smul_left] at eq
    apply le_of_mul_le_mul_left _ pa
    rw [da,← abs_of_pos pa,← abs_mul]
    have z : (1-a)*(contrast c ξ x - contrast c v x) = a*(contrast c q x - contrast c p x) := by
      unfold contrast;linarith
    rw [z,abs_mul,abs_of_pos ha,mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ((add_le_add (hq _ hx) (hp _ hx)).trans
      (by norm_num))) ha.le

end

section

def region (K : Set E) (c : E) (s : Finset E) (r : ℝ) :=
  {x | x ∈ K ∧ ∀ ξ ∈ s, r ≤ contrast c ξ x}

theorem region_compact (hK : Body K) (c : E) (s : Finset E) (r : ℝ) :
    IsCompact (region K c s r) := by
  rw [show region K c s r = K ∩ ⋂ ξ ∈ s, {x | r ≤ contrast c ξ x} by
    ext x; simp [region]]
  exact hK.compact.inter_right (isClosed_biInter fun ξ _ =>
    isClosed_le continuous_const (by unfold contrast;fun_prop))

theorem region_convex (hK : Body K) (c : E) (s : Finset E) (r : ℝ) :
    Convex ℝ (region K c s r) := by
  intro x hx y hy a b ha hb e
  refine ⟨hK.convex hx.1 hy.1 ha hb e,fun v hv => ?_⟩
  rw [contrast_affine _ _ _ _ e]
  exact le_trans (le_of_eq (by rw [← add_mul,e,one_mul]))
    (add_le_add (mul_le_mul_of_nonneg_left (hx.2 v hv) ha)
      (mul_le_mul_of_nonneg_left (hy.2 v hv) hb))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem missing_copy (hK : Body K) {U W : Set E} (cu : IsCompact U) (su : U ⊆ K)
    {p : E} {l : ℝ} (hl : 0 < l) (pl : l < 1)
    (sub : shrink p (1-l) U ⊆ U) (w : W ⊆ U \ shrink p (1-l) U) :
    volume.real W ≤ (1-(1-l)^Module.finrank ℝ E) * volume.real K := by
  have a : 0 ≤ 1-l := sub_nonneg.mpr pl.le
  have e := measureReal_mono (μ := volume) w
    (measure_ne_top_of_subset sdiff_subset cu.measure_lt_top.ne)
  rw [measureReal_sdiff sub (shrink_compact cu _ _).measurableSet cu.measure_lt_top.ne,
    shrink_vol p a,← one_sub_mul] at e
  exact e.trans (mul_le_mul_of_nonneg_left (measureReal_mono su hK.compact.measure_lt_top.ne)
    (sub_nonneg.mpr (pow_le_one₀ a (sub_le_self _ hl.le))))

/-- A slab is small in relative volume when one point realizes
a unit value. The sign of this value is immaterial. -/
theorem thin_slab (hK : Body K) {c v y : E} (hy : y ∈ K) (e : |contrast c v y| = 1)
    {l : ℝ} (hl : 0 < l) (pl : l < 1)
    {W : Set E} (h : ∀ x ∈ W, x ∈ K ∧ |contrast c v x| ≤ l/4) :
    volume.real W ≤ (1-(1-l)^Module.finrank ℝ E) * volume.real K := by
  let f := fun x => contrast c v y * contrast c v x
  let U := K ∩ {x | -(l/4) ≤ f x}
  have cu : IsCompact U := hK.compact.inter_right (isClosed_le continuous_const
    (by unfold f contrast;fun_prop))
  have g (x) : |f x| = |contrast c v x| := by unfold f; rw [abs_mul,e,one_mul]
  have z (x) (hx : x ∈ shrink y (1-l) U) : x ∈ K ∧ l/4 < f x := by
    obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := hx
    have q : 0 ≤ 1-l := sub_nonneg.mpr pl.le
    have s : 1-(1-l) = l := by ring
    change (1-(1-l)) • y + (1-l) • p ∈ K ∧ l/4 < f ((1-(1-l)) • y + (1-l) • p)
    rw [s]
    refine ⟨hK.convex hy hp.1 hl.le q (by ring),?_⟩
    have a : f (l • y + (1-l) • p) = l + (1-l) * f p := by
      unfold f
      rw [contrast_affine _ _ _ _ (by ring)]
      have b : contrast c v y ^ 2 = 1 := by rw [← sq_abs,e,one_pow]
      linear_combination l*b
    rw [a]
    have w : -(l/4) ≤ f p := hp.2
    nlinarith [mul_le_mul_of_nonneg_left w q]
  refine missing_copy hK cu inter_subset_left hl pl (p := y)
    (fun x hx => ⟨(z x hx).1,show -(l/4) ≤ f x by linarith [(z x hx).2]⟩) ?_
  intro x hx
  have b := h x hx
  have j := abs_le.mp ((g x).le.trans b.2)
  exact ⟨⟨b.1,j.1⟩,fun d => (z _ d).2.not_ge j.2⟩

private theorem centre_contrast (hK : Body K) {c v : E}
    (h : ∀ x ∈ K, 0 ≤ contrast c v x) (x : E) (hx : x ∈ K) :
    contrast c v x ≤ 2 * 2^Module.finrank ℝ E * contrast c v (centre K) := by
  obtain ⟨y,hy,eq,_⟩ := hK.max_support 0 (-v)
  rw [sub_zero] at eq
  have d (z : E) : depth hK (-v) z = contrast c v z - contrast c v y := by
    unfold contrast depth
    rw [show hK.support 0 (-v) = _ from eq,inner_neg_left,inner_neg_left,inner_sub_right,
      inner_sub_right]
    ring
  have b := centre_le hK hK (Subset.refl _) hx (-v)
  rw [d,d] at b
  have m : (1:ℝ) ≤ 2 * 2 ^ Module.finrank ℝ E :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  linarith only [b,le_mul_of_one_le_left (h y hy) m]

/-- A common inner margin for every number of faces. If the centroid
does not have enough slack, one constraint confines the entire cell to
a thin slab. The empty-interior case costs zero volume. -/
theorem margin {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : Set E, Body C → ∀ c : E, ∀ s : Finset E,
      (∀ v ∈ s, ∃ y ∈ C, |contrast c v y| = 1) →
      volume.real (region C c s 0 \ region C c s (2*δ)) ≤ ε * volume.real C := by
  let n := Module.finrank ℝ E
  have t : Tendsto (fun l : ℝ => 1-(1-l)^n) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun l : ℝ => 1-(1-l)^n) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨l,hl,pl,small⟩ := (show ∀ᶠ l : ℝ in 𝓝[>] 0,
      0 < l ∧ l < 1 ∧ 1-(1-l)^n < ε from
    (show ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < l from self_mem_nhdsWithin).and ((eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds zero_lt_one)).and (t.eventually (gt_mem_nhds he)))).exists
  let D := (2:ℝ)*2^n
  have pd : 0 < D := by unfold D;positivity
  let r := l/4/D
  have pr : 0 < r := by unfold r;positivity
  refine ⟨l*r/2,by positivity,fun C hC c s norm => ?_⟩
  let U := region C c s 0
  have cu := region_compact hC c s 0
  have cv := region_convex hC c s 0
  have sub : U ⊆ C := fun _ h => h.1
  by_cases full : (interior U).Nonempty
  · have hU : Body U := ⟨cv,cu,full⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right small.le (measureReal_nonneg (μ := volume) (s := C)))
    by_cases good : ∀ v ∈ s, r ≤ contrast c v (centre U)
    · have h (x) (hx : x ∈ shrink (centre U) (1-l) U) :
          x ∈ U ∧ x ∈ region C c s (2*(l*r/2)) := by
        obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := hx
        have q := sub_nonneg.mpr pl.le
        have eq : 1-(1-l)+(1-l) = 1 := sub_add_cancel _ _
        have m := hU.convex (centre_mem hU) hy (by linarith) q eq
        refine ⟨m,sub m,fun v hv => ?_⟩
        change 2*(l*r/2) ≤ contrast c v ((1-(1-l)) • centre U + (1-l) • y)
        rw [contrast_affine _ _ _ _ eq,show 1-(1-l) = l by ring]
        linarith only [mul_le_mul_of_nonneg_left (good v hv) hl.le,
          mul_nonneg q (hy.2 v hv)]
      exact missing_copy hC cu sub hl pl (fun x hx => (h x hx).1)
        (fun x hx => ⟨hx.1,fun k => hx.2 (h x k).2⟩)
    push Not at good
    obtain ⟨v,hv,b⟩ := good
    obtain ⟨y,hy,ey⟩ := norm v hv
    refine thin_slab hC hy ey hl pl (fun x hx => ⟨sub hx.1,?_⟩)
    rw [abs_of_nonneg (hx.1.2 v hv)]
    exact (centre_contrast hU (fun _ m => m.2 v hv) _ hx.1).trans
      ((mul_le_mul_of_nonneg_left b.le pd.le).trans_eq (mul_div_cancel₀ _ pd.ne'))
  have null := cv.addHaar_frontier volume
  change volume (frontier U) = 0 at null
  rw [frontier,not_nonempty_iff_eq_empty.mp full,sdiff_empty,cu.isClosed.closure_eq] at null
  rw [measureReal_def,measure_mono_null (show region C c s 0 \ region C c s (2*(l*r/2)) ⊆ U from sdiff_subset) null,
    ENNReal.toReal_zero]
  exact mul_nonneg he.le measureReal_nonneg

end

end Matheron.Caps
