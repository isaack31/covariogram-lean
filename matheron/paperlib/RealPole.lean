import PoleFrequency
import GenericFibre

/-! No slab, transform estimate or assumption on weighted sections
is needed for a zero-ratio direction with real contact means. -/
open Set MeasureTheory MeasureTheory.Measure Filter Matheron.Boundary
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Contact
open Liu
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

variable {K L : Set E} {D : Set X} {hd : Body D} {n : X} {z : ℕ → V} {s h : ℕ → ℝ}

theorem RealPole.sections {escape : Prop} (p : RealPole K L z D hd n h escape) (unit : ‖n‖ = 1) :
    SectionLift K L z hd n s h escape := by
  intro k l P mono scale _ _
  obtain ⟨φ,J,e,d,t,w,b,mφ,c,tiny,pb,esc,sign,data⟩ := p.pick mono
  let r (j : ℕ) := h (k (φ j))
  obtain ⟨ψ,ζ,a,mψ,re,nz,bd,freq,eq⟩ := normalized_pole (w := w) (h := r) pb
    (fun j => (data j).2)
  have link (j : ℕ) : t (ψ j) = d (ψ j) +
      (((a j:ℂ)+Complex.I)*(w (ψ j)).im) • baseAxis e n := by
    rw [← (eq j).2]
    exact (data _).1
  obtain ⟨m,C,A,W,pC,coord,width,raw,tr⟩ := c.slabs (h := r ∘ ψ) (l := l ∘ (φ ∘ ψ))
    (z := t ∘ ψ) (s := fun j => (w (ψ j)).im) (v := d ∘ ψ)
    unit (fun j => (data (ψ j)).2.2.1) (fun j => (scale (φ (ψ j))).1) pb freq (tiny.comp mψ.tendsto_atTop)
    (Eventually.of_forall fun j => ⟨(eq j).1,(data (ψ j)).2.2.2.1,link j⟩)
  have far (u : escape) : Tendsto (fun j => a j*W j) atTop atTop := by
    have lim := (esc u).comp mψ.tendsto_atTop
    refine (lim.atTop_mul_const (middle_chord hd unit).1).congr' ?_
    filter_upwards with j
    have eqr := congrArg Complex.re (eq j).2
    rw [Complex.mul_re,Complex.add_re,Complex.I_re,Complex.ofReal_re,add_zero,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at eqr
    change |(w (ψ j)).re| * normalWidth D n = _
    rw [abs_of_nonneg (data (ψ j)).2.1,eqr,width,mul_assoc]
  refine ⟨φ ∘ ψ,ζ,m,C,b,A,W,a,mφ.comp mψ,re,nz,bd,pC,?_,far,.inr ⟨raw,tr⟩⟩
  filter_upwards [coord] with j hj
  refine ⟨hj.1,?_⟩
  have sm := hj.2
  rcases sign with ⟨rfl,first⟩|⟨rfl,last⟩
  · left
    rw [Function.comp_apply,first] at sm
    exact sm
  right
  rw [Function.comp_apply,last] at sm
  exact sm


/-- Specialization to the frequencies of ScaledAt. A fixed positive
axis multiplier determines the admissible height once for all scales. -/
theorem realPole_of_axis {e : Frame} (ck : RealContact K e D hd n)
    (cl : RealContact L e D hd n) {i u : V} {r c : ℝ} (pr : 0 < r) (pc : 0 < c)
    (bound : 513*c*r ≤ 1) (axis : i = (r:ℂ) • baseAxis e n)
    {v : ℕ → V} {δ w : ℕ → ℂ}
    (small : Tendsto v atTop (𝓝 0)) (delta : Tendsto δ atTop (𝓝 0))
    (large : Tendsto (fun j => (w j).im) atTop atTop)
    (sector : ∀ᶠ j in atTop, ‖w j‖ ≤ 513*(w j).im) :
    RealPole K L (fun j => v j + δ j • u + w j • i) D hd n (fun j => c/(w j).im) := by
  have sm := small.add (delta.smul (tendsto_const_nhds (x := u)))
  have zero : (0:ℂ) • u = 0 := by ext1 x; exact zero_mul _
  rw [zero,add_zero] at sm
  refine ⟨e,_,fun j => w j * r,c*r,ck,cl,sm,mul_pos pc pr,False.elim,?_⟩
  filter_upwards [large.eventually (eventually_gt_atTop (0:ℝ)),sector] with j pj hj
  refine ⟨?_,?_,?_,?_⟩
  · rw [axis]
    congr 1
    ext1 x
    exact (mul_assoc _ _ _).symm
  · simpa only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
      using mul_pos pj pr
  · rw [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
    field_simp
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg pr.le]
  exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj pr.le)
    (div_pos pc pj).le).trans_eq (show c / (w j).im * (513 * (w j).im * r) = 513*c*r by
      field_simp)).trans bound

/-- This residual statement does not assert that the good set has
positive angular surface measure. -/
theorem generic_realContact {P Q : Set E} (hk : Body K) (sum : K = P+Q)
    (e : Frame) (proj : ∀ x, (e x).1 = 0 ↔ x ∈ directions P) :
    ∀ᶠ r in residual ℝ, ∀ b : ℝ, b ≠ 0 →
      RealContact K e _ (frame_body e hk) (b • (unit2 0 + r • unit2 1)) := by
  have cv : Convex ℝ (e '' K) := hk.convex.linear_image e.toLinearEquiv.toLinearMap
  filter_upwards [generic_section_mean (hk.compact.image e.continuous) cv (frame_body e hk)]
    with r good b nb
  obtain ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,face,avg⟩ := good b nb
  rw [sum] at hx
  obtain ⟨p,hp,q,hq,rfl⟩ := hx
  exact ⟨hk,rfl,_,sum_fibre_pos hk sum proj hp hq rfl,face,avg⟩


open Matheron.Surface
variable {U R b c δ M : ℝ} {A : SideChart D n δ M} {B : SideChart D (-n) δ M}
  (pu : 0 < U) (hr : 2 ≤ R) (pb : 0 < b) (pc : 0 < c)
  (gap : 4*(1+c) < R*((1/8)*min (1/U) b)) (hn : ‖n‖ = 1)
  (pd : 0 < δ) (shear : A.chart.q = B.chart.q) (flip : B.chart.e 0 = -A.chart.e 0)
  (ra : RegularPole D A.chart.p n)
  (big : Tendsto s atTop atTop)
  (good : ∀ᶠ j in atTop, GoodScale (surface (body hd)) U R n (s j) ∧
    b*Real.exp (-s j) ≤ h j ∧ h j ≤ c*Real.exp (-s j))

include pu hr pb pc gap hn pd shear flip ra big good

theorem one_pole_conflict {escape : Prop}
    (ratio : SupportRatio D A.chart.p B.chart.p n 0 ∨ escape)
    (bound : LiftOne K L z hd n s h escape)
    (kills : ∀ j, exponentialTransform K (z j) = 0 ∧ exponentialTransform L (-z j) = 0) :
    False := by
  obtain ⟨k,l,P,mono,scale,plus,minus,lower⟩ :=
    one_pole_profile hd pu hr pb pc gap hn pd shear flip ra ratio big good
  obtain ⟨ζ,C,re,nz,bd,_,up⟩ := bound k l P mono scale plus minus
  obtain ⟨ε,pe,pos⟩ := lower ζ re nz bd
  obtain ⟨ρ,small,lo⟩ := ((up ε pe).and_eventually pos).exists
  obtain ⟨j,le,gt⟩ := (small.and_eventually lo).exists
  exact gt.not_ge (by simpa only [edgeSize,(kills (k j)).1,(kills (k j)).2,norm_zero,
    zero_mul,zero_add,mul_zero,zero_div,add_zero] using le)

/-- Either a vanishing rear chord or an unbounded real displacement
tending to infinity in modulus eliminates the rear contribution. -/
theorem RealPole.exclusion {r : ℝ} {escape : Prop}
    (ratio : SupportRatio D A.chart.p B.chart.p n r) (lt : r < 1)
    (active : r = 0 ∨ escape) (p : RealPole K L z D hd n h escape) :
    ∀ᶠ j in atTop, ¬ (exponentialTransform K (z j) = 0 ∧ exponentialTransform L (-z j) = 0) := by
  by_contra fail
  obtain ⟨φ,mφ,kills⟩ := extraction_of_frequently_atTop fail
  have act : RealPole K L (z ∘ φ) D hd n (h ∘ φ) escape := by
    obtain ⟨e,v,w,t,hk,hl,lim,pt,esc,data⟩ := p
    exact ⟨e,v ∘ φ,w ∘ φ,t,hk,hl,lim.comp mφ.tendsto_atTop,pt,
      fun x => (esc x).comp mφ.tendsto_atTop,mφ.tendsto_atTop.eventually data⟩
  have gr := mφ.tendsto_atTop.eventually good
  have lg := big.comp mφ.tendsto_atTop
  refine one_pole_conflict (s := s ∘ φ) (h := h ∘ φ) (z := z ∘ φ) (hd := hd)
    (K := K) (L := L) pu hr pb pc gap hn pd shear flip ra lg gr
    (active.imp_left (fun eq : r = 0 => by rw [← eq]; exact ratio)) ?_ kills
  apply (act.sections hn).lift pu pc (R := R) hn
    (rear_chord hd hn pd shear flip ra ratio lt) lg
  filter_upwards [gr] with j hj
  exact ⟨hj.1,lt_of_lt_of_le (by positivity) hj.2.1,hj.2.2⟩

/-- At zero ratio the real part is unrestricted. -/
theorem RealPole.nonvanishing (ratio : SupportRatio D A.chart.p B.chart.p n 0)
    (p : RealPole K L z D hd n h) :
    ∀ᶠ j in atTop, ¬ (exponentialTransform K (z j) = 0 ∧ exponentialTransform L (-z j) = 0) :=
  RealPole.exclusion pu hr pb pc gap hn pd shear flip ra big good ratio zero_lt_one
    (.inl rfl) p

end Matheron.Contact
