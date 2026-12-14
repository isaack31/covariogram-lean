import ConeCells
import CapPacking
import CapPolar

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.Caps
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E}

section

/-- A measurable tie convention may be chosen separately. Only the
strict and weak inequalities for a finite set of central forms matter. -/
def Between (c : E) (s : Finset E) (A : Set E) : Prop :=
  (∀ x ∈ A, ∀ v ∈ s, 0 ≤ contrast c v x) ∧ (∀ x, (∀ v ∈ s, 0 < contrast c v x) → x ∈ A)

def sector [MeasurableSpace E] (c : E) (A : Set E) : Prop :=
  MeasurableSet A ∧ ∃ s : Finset E, (∀ v ∈ s, v ≠ 0) ∧ Between c s A

variable [FiniteDimensional ℝ E]

private theorem normalization (hK : Body K) (c : E) {v : E} (hv : v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ Polar K c (r • v) ∧ ∃ y ∈ K, |contrast c (r • v) y| = 1 := by
  obtain ⟨y,hy,max⟩ := hK.compact.exists_isMaxOn (hK.full.mono interior_subset)
    (show ContinuousOn (fun x => |contrast c v x|) K by unfold contrast;fun_prop)
  let m := |contrast c v y|
  have pm : 0 < m := by
    by_contra! h
    obtain ⟨R,b⟩ := (polar_body hK c).compact.isBounded.exists_norm_le
    let r := (|R|+1)/‖v‖
    have pr : 0 < r := div_pos (by positivity) (norm_pos_iff.mpr hv)
    have l : Polar K c (r • v) := by
      intro x hx
      rw [contrast,real_inner_smul_left,abs_mul,abs_of_pos pr]
      exact (mul_nonpos_of_nonneg_of_nonpos pr.le ((max hx).trans h)).trans zero_le_one
    have f := b _ l
    rw [norm_smul,Real.norm_of_nonneg pr.le,show r*‖v‖ = |R|+1 from
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)] at f
    linarith [le_abs_self R]
  refine ⟨m⁻¹,inv_pos.mpr pm,fun x hx => ?_,y,hy,?_⟩
  · rw [contrast,real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr pm),
      inv_mul_le_iff₀ pm,mul_one]
    exact max hx
  · rw [contrast,real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr pm)]
    exact inv_mul_cancel₀ pm.ne'

theorem sector.normalize [MeasurableSpace E] {c : E} {A : Set E} (h : sector c A) (hK : Body K) :
    ∃ s : Finset E, Between c s A ∧ (∀ v ∈ s, Polar K c v) ∧
      ∀ v ∈ s, ∃ y ∈ K, |contrast c v y| = 1 := by
  classical
  obtain ⟨_,s,ns,m,n⟩ := h
  choose r pr pol best using fun v : s => normalization hK c (ns v v.property)
  let f := fun v : s => (r v) • v.val
  have e (v : s) (x) : contrast c (f v) x = r v * contrast c v.val x :=
    real_inner_smul_left _ _ _
  refine ⟨Finset.univ.image f,⟨fun x hx v hv => ?_,fun x b => n _ (fun v hv => ?_)⟩,
    fun v hv => ?_,fun v hv => ?_⟩
  · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hv
    rw [e]
    exact mul_nonneg (pr w).le (m x hx w w.property)
  · let w : s := ⟨v,hv⟩
    have l := b (f w) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [e] at l
    exact pos_of_mul_pos_right l (pr w).le
  · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hv
    exact pol w
  · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hv
    exact best w

def ramp (d x : ℝ) := min 1 (max 0 ((x-d)/d))

theorem ramp_continuous (d : ℝ) : Continuous (ramp d) := by unfold ramp;fun_prop

theorem ramp_bounds (d x : ℝ) : |ramp d x| ≤ 1 := by
  unfold ramp
  rw [abs_of_nonneg (le_min zero_le_one (le_max_left _ _) : 0 ≤ ramp d x)]
  exact min_le_left _ _

theorem ramp_low {x d : ℝ} (hd : 0 < d) (h : x ≤ d) : ramp d x = 0 := by
  rw [ramp,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hd.le),
    min_eq_right zero_le_one]

theorem ramp_high {x d : ℝ} (hd : 0 < d) (h : 2*d ≤ x) : ramp d x = 1 :=
  min_eq_left (le_max_of_le_right ((le_div_iff₀ hd).mpr (by linarith)))

variable [MeasurableSpace E] [BorelSpace E]

/-- Approximate every sector by at most k continuous factors on C.
Outside an exceptional set of small relative volume equality is exact. -/
theorem sector_approximation {ε : ℝ} (he : 0 < ε) :
    ∃ (d : ℝ) (k : ℕ), 0 < d ∧ ∀ C : Set E, Body C → ∀ c : E, ∀ A : Set E, sector c A →
      ∃ (s : Finset E) (B : Set E), s.card ≤ k ∧ (∀ v ∈ s, Polar C c v) ∧
        MeasurableSet B ∧ B ⊆ C ∧ volume.real B ≤ ε * volume.real C ∧ ∀ x ∈ C, x ∉ B →
        A.indicator (fun _ => (1:ℝ)) x = ∏ v ∈ s, ramp d (contrast c v x) := by
  classical
  obtain ⟨d,pd,margin⟩ := margin (E := E) he
  obtain ⟨k,net⟩ := polar_net (E := E) pd
  refine ⟨d,k,pd,fun C hC c A h => ?_⟩
  obtain ⟨s,⟨l,r⟩,ps,norm⟩ := h.normalize hC
  obtain ⟨t,ts,size,cov⟩ := net C hC c s ps
  let B := region C c s 0 \ region C c s (2*d)
  refine ⟨t,B,size,fun v hv => ps v (ts hv),
    (region_compact hC c s 0).measurableSet.diff (region_compact hC c s _).measurableSet,
    fun x hx => hx.1.1,margin C hC c s norm,fun x hx out => ?_⟩
  by_cases m : x ∈ A
  · have j : x ∈ region C c s (2*d) := by
      by_contra ng
      exact out ⟨⟨hx,l x m⟩,ng⟩
    rw [indicator_of_mem m]
    exact (Finset.prod_eq_one (fun v hv => ramp_high pd (j.2 v (ts hv)))).symm
  · rw [indicator_of_notMem m]
    have w : ¬ ∀ v ∈ s, 0 < contrast c v x := fun a => m (r x a)
    push Not at w
    obtain ⟨v,hv,b⟩ := w
    obtain ⟨u,hu,near⟩ := cov v hv
    have low : contrast c u x ≤ d := by linarith [(abs_le.mp (near x hx)).1]
    exact (Finset.prod_eq_zero hu (ramp_low pd low)).symm

end

variable [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] in
private theorem measurable_minimum (s : Finset E) (ne : s.Nonempty)
    (f : E → E → ℝ) (cf : ∀ u, Continuous (f u)) :
    ∃ r : E → E, Measurable r ∧ (∀ x, r x ∈ s) ∧ ∀ x, ∀ v ∈ s, f (r x) x ≤ f v x := by
  classical
  let : Nonempty ↥s := by
    obtain ⟨u,hu⟩ := ne
    exact ⟨⟨u,hu⟩⟩
  obtain ⟨e,onto⟩ := exists_surjective_nat ↥s
  let P (x : E) (k : ℕ) := ∀ v : s, f (e k) x ≤ f v x
  have hp (x : E) : ∃ k, P x k := by
    obtain ⟨u,hu,b⟩ := s.exists_min_image (fun v => f v x) ne
    obtain ⟨k,hk⟩ := onto ⟨u,hu⟩
    exact ⟨k,fun v => by rw [hk]; exact b v v.property⟩
  have hm (k : ℕ) : MeasurableSet {x | P x k} := by
    rw [show {x | P x k} = ⋂ v : s, {x | f (e k) x ≤ f v x} by ext; simp [P]]
    exact MeasurableSet.iInter fun v => measurableSet_le (cf _).measurable (cf _).measurable
  exact ⟨fun x => (e (Nat.find (hp x))).val,
    (measurable_of_countable (fun k => (e k).val)).comp (measurable_find hp hm),
    fun x => (e (Nat.find (hp x))).property,fun x v hv => Nat.find_spec (hp x) ⟨v,hv⟩⟩

theorem subdivision (hK : Body K) {c : E} (s : Finset E) (ne : s.Nonempty)
    (unit : ∀ v ∈ s, ‖v‖ = 1) (pos : ∀ v ∈ s, 0 < depth hK v c) :
    ∃ r : E → E, Measurable r ∧ (∀ x, r x ∈ s) ∧ (∀ x, x ∈ cell hK c (s : Set E) (r x)) ∧
      ∀ v ∈ s, sector c {x | r x = v} := by
  classical
  let f := fun u x => depth hK u x / depth hK u c
  obtain ⟨r,m,mem,b⟩ := measurable_minimum s ne f (by intros;unfold f depth;fun_prop)
  refine ⟨r,m,mem,b,fun u hu => ?_⟩
  let d := fun v => (depth hK v c)⁻¹
  let a := fun v => d u • u - d v • v
  have eq (v) (hv : v ∈ s) (x) : contrast c (a v) x = f v x - f u x := by
    have e (w) (hw : w ∈ s) : f w x = 1 - d w * ⟪w,x-c⟫ := by
      unfold f d
      rw [inner_sub_right,inv_mul_eq_div,← div_self (pos w hw).ne',← sub_div]
      unfold depth; ring
    rw [e v hv,e u hu,contrast,show a v = d u • u - d v • v from rfl,inner_sub_left,
      real_inner_smul_left,real_inner_smul_left]; ring
  refine ⟨m (measurableSet_singleton _),(s.erase u).image a,?_,?_,?_⟩
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨diff,hv⟩ := Finset.mem_erase.mp hv
    intro h
    have e : d u • u = d v • v := sub_eq_zero.mp h
    have l := congrArg norm e
    rw [norm_smul,norm_smul,unit u hu,unit v hv,mul_one,mul_one,
      Real.norm_of_nonneg (inv_pos.mpr (pos u hu)).le,
      Real.norm_of_nonneg (inv_pos.mpr (pos v hv)).le] at l
    change d u = d v at l
    rw [l] at e
    exact diff (smul_right_injective E (inv_pos.mpr (pos v hv)).ne' e.symm)
  · intro x hx y hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    have l := Finset.mem_of_mem_erase hv
    rw [eq v l,← show r x = u from hx]
    exact sub_nonneg.mpr (b x v l)
  · intro x h
    change r x = u
    by_contra e
    have j := h _ (Finset.mem_image_of_mem a (Finset.mem_erase.mpr ⟨e,mem x⟩))
    rw [eq _ (mem x)] at j
    exact (sub_pos.mp j).not_ge (b x u hu)

variable [FiniteDimensional ℝ E] {hK : Body K}

/-- A finite family of normals on the regular graph covers its
contact points after the same enlargement as in the shell estimate. -/
theorem Patch.cover (Q : Patch hK) {t : ℝ} (ht : 0 < t) :
    ∃ s : Finset E, (∀ v ∈ s, ∃ z ∈ Q.graph, z.2 = v) ∧
      (s : Set E).PairwiseDisjoint (fun u => core (cap hK u t)) ∧
      (∀ z ∈ Q.graph, ∃ v ∈ s, depth hK v z.1 ≤ 4 * 2 ^ Module.finrank ℝ E * t) := by
  classical
  let U := fun z : Q.graph => {a : E × E | depth hK z.val.2 a.1 < t}
  have o (z) : IsOpen (U z) := isOpen_lt (by unfold depth;fun_prop) continuous_const
  have cov : Q.graph ⊆ ⋃ z, U z := fun a ha =>
    mem_iUnion.mpr ⟨⟨a,ha⟩,show depth hK a.2 a.1 < t by rw [Q.support a ha];exact ht⟩
  obtain ⟨l,h⟩ := Q.compact.elim_finite_subcover U o cov
  obtain ⟨s,sub,dis,k⟩ := selection hK ht (l.image (fun z => z.val.2))
  refine ⟨s,fun v hv => ?_,dis,fun z hz => ?_⟩
  · obtain ⟨a,_,e⟩ := Finset.mem_image.mp (sub hv)
    exact ⟨a.val,a.property,e⟩
  obtain ⟨a,ha,y⟩ := mem_iUnion₂.mp (h hz)
  obtain ⟨v,hv,b⟩ := k _ (Finset.mem_image_of_mem _ ha)
  exact ⟨v,hv,(b (show z.1 ∈ cap hK a.val.2 t from
    ⟨Q.inside z hz,(show depth hK a.val.2 z.1 < t from y).le⟩)).2⟩

/-- The selected support cells use a depth t⁻¹/A, whereas their
residuals are normalized at depth t⁻¹. A stays fixed in this estimate. -/
theorem Patch.packed (Q : Patch hK) (ne : Q.graph.Nonempty) {c : E} (hc : c ∈ interior K)
    {A : ℝ} (pa : 1 ≤ A) :
    ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, 0 < t →
      ∃ (s : Finset E) (r : E → E), Measurable r ∧ (∀ x, r x ∈ s) ∧
        (∀ v ∈ s, ∃ z ∈ Q.graph, z.2 = v) ∧
        (∀ v ∈ s, sector c {x | r x = v}) ∧
        (∀ x, x ∈ cell hK c (s : Set E) (r x)) ∧
        (∀ z ∈ Q.graph, ∃ v ∈ s, depth hK v z.1 ≤
          4 * 2 ^ Module.finrank ℝ E * (t⁻¹/A)) ∧
        (∑ v ∈ s, volume.real (cap hK v t⁻¹)) ≤ L*t⁻¹ := by
  obtain ⟨C,pC,h⟩ := shell_volume hK
  obtain ⟨m,_,pm,_,_,b⟩ := centre_bounds hK hc
  let n := Module.finrank ℝ E
  have p := zero_lt_one.trans_le pa
  let L := A^n * 2^n * C / A
  refine ⟨L+1,by unfold L; positivity,fun t ht => ?_⟩
  have q : 0 < t⁻¹/A := by positivity
  obtain ⟨s,src,dis,cov⟩ := Q.cover q
  have unit (v) (hv : v ∈ s) : ‖v‖ = 1 := by
    obtain ⟨z,hz,rfl⟩ := src v hv
    exact Q.unit z hz
  obtain ⟨z,hz⟩ := ne
  obtain ⟨v,hv,_⟩ := cov z hz
  obtain ⟨r,mr,mem,minim,cells⟩ := subdivision hK s ⟨v,hv⟩ unit
    (fun u hu => pm.trans_le (b _ (unit u hu)).1)
  refine ⟨s,r,mr,mem,src,cells,minim,cov,?_⟩
  have pk := (packing hK q s unit dis).trans
    (mul_le_mul_of_nonneg_left (h _ q) (by positivity))
  calc
    _ ≤ ∑ v ∈ s, A^n * volume.real (cap hK v (t⁻¹/A)) := by
      refine Finset.sum_le_sum fun u _ => ?_
      simpa only [mul_div_cancel₀ _ p.ne'] using growth hK u (t⁻¹/A) pa
    _ ≤ A^n * (2^n * (C * (t⁻¹/A))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left pk (by positivity)
    _ = L*t⁻¹ := by unfold L;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (inv_pos.mpr ht).le

end Matheron.Caps
