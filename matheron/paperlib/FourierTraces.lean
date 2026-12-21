import PairedWindows

/-! Freeze the vertical character at the centre of a moving test.
The comparison on each box works for every continuous limiting weight.
Only the exponential construction uses the unit modulus of the character. -/
open Set MeasureTheory Filter Matheron.Boundary Matheron.Liu
open scoped Topology ComplexConjugate unitInterval RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Tangential
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "X₆" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (X₆ →L[ℝ] ℂ)
local notation "Frame" => (X₆ ≃L[ℝ] (X × Y))
variable {J : Set (X × Y)} {C : ArcChart} {h l : ℕ → ℝ} {d : ChordSides}
  {G H : Field} {g : Y → ℂ} {c : ℂ} {y : Point}

def LocalWeightNear (J : Set (X × Y)) (C : ArcChart) (h l : ℕ → ℝ)
    (G : Field) (g : Y → ℂ) (y : Point) : Prop :=
  ∀ M > 0, ∀ ε > (0:ℝ), ∀ᶠ i in near y,
    ∃ (b : Base → ℂ) (f : Y → ℂ), Continuous b ∧ Continuous f ∧
      ∀ z ∈ box M, let T := sec4 J (C.fromEnd (l i.1) (h i.1) z)
      G i z = b z * ∫ v in T, f v ∧ ∀ v ∈ T, ‖b z*f v-g v‖ ≤ ε

def LocalWeightAt (J : Set (X × Y)) (C : ArcChart) (h l : ℕ → ℝ)
    (G : Field) (g : Y → ℂ) : Prop :=
  ∀ y, LocalWeightNear J C h l G g y

theorem LocalWeightNear.conjugate (w : LocalWeightNear J C h l G g y) :
    LocalWeightNear J C h l (fun i z => conj (G i z)) (fun v => conj (g v)) y := by
  intro M pm ε pe
  filter_upwards [w M pm ε pe] with i hi
  obtain ⟨b,f,cb,cf,row⟩ := hi
  refine ⟨fun z => conj (b z),fun v => conj (f v),Complex.continuous_conj.comp cb,
    Complex.continuous_conj.comp cf,?_⟩
  intro z hz
  obtain ⟨eq,close⟩ := row z hz
  constructor
  · rw [eq,map_mul,integral_conj]
  intro v hv
  have lt := close v hv
  rw [← Complex.norm_conj (b z*f v-g v),map_sub,map_mul] at lt
  exact lt

private def frozenField (J : Set (X × Y)) (C : ArcChart) (h l : ℕ → ℝ)
    (g : Y → ℂ) : Field :=
  fun i z => ∫ v in sec4 J (C.fromEnd (l i.1) (h i.1) z), g v

private theorem frozen_limit (cg : Continuous g) (lim : PoleLimits J C h l d) :
    SectionLimit d (frozenField J C h l g) (∫ v in sec4 J C.p, g v) := by
  have eq := lim g (fun _ => 0) (fun _ => 0) cg
    (fun _ => ⟨0,Eventually.of_forall fun _ => by simp⟩)
  have same : poleField J C h l g (fun _ => 0) (fun _ => 0) = frozenField J C h l g := by
    funext i z
    simp [frozenField,poleField,baseWeight]
  rw [same] at eq
  exact eq

private theorem LocalWeightNear.close (w : LocalWeightNear J C h l G g y)
    (k : IsCompact J) (cg : Continuous g) :
    ∀ M > 0, ∀ ε > (0:ℝ), ∀ᶠ i in near y,
      IntegrableOn (G i) (box M) ∧ ∀ z ∈ box M,
        ‖G i z - frozenField J C h l g i z‖ ≤ ε := by
  let P (i : Input) := C.fromEnd (l i.1) (h i.1)
  intro M pm ε pe
  let R := volume.real (Prod.snd '' J)
  have pr : 0 ≤ R := measureReal_nonneg
  let δ := ε/(R+1)
  have pd : 0 < δ := div_pos pe (by positivity)
  filter_upwards [w M pm δ pd] with i hi
  obtain ⟨b,f,cb,cf,row⟩ := hi
  have int : IntegrableOn (fun z => ∫ v in sec4 J (P i z), f v) (box M) := by
    simpa [fibreWeight,P] using fibreWeight_integrable k cf
      (C.continuous_fromEnd (l i.1) (h i.1)).measurable MeasurableSet.univ M
  refine ⟨(int.continuousOn_mul cb.continuousOn (compact_box M)).congr ?_,?_⟩
  · filter_upwards [ae_restrict_mem (compact_box M).measurableSet] with z hz
    exact (row z hz).1.symm
  intro z hz
  let T := sec4 J (P i z)
  have kt : IsCompact T := sec4_compact k _
  have sub : T ⊆ Prod.snd '' J := fun v hv => ⟨(P i z,v),hv,rfl⟩
  have le : volume.real T ≤ R := measureReal_mono sub (k.image continuous_snd).measure_lt_top.ne
  have diff : G i z - frozenField J C h l g i z = ∫ v in T, b z*f v-g v := by
    rw [(row z hz).1,← integral_const_mul]
    exact (integral_sub ((continuous_const.mul cf).continuousOn.integrableOn_compact kt)
      (cg.continuousOn.integrableOn_compact kt)).symm
  rw [diff]
  refine (norm_setIntegral_le_of_norm_le_const kt.measure_lt_top (C := δ) ?_).trans ?_
  · exact (row z hz).2
  exact (mul_le_mul_of_nonneg_left (le.trans (le_add_of_nonneg_right zero_le_one))
    pd.le).trans_eq (div_mul_cancel₀ _ (by positivity : R+1 ≠ 0))

theorem LocalWeightAt.limit (w : LocalWeightAt J C h l G g) (k : IsCompact J)
    (cg : Continuous g) (lim : PoleLimits J C h l d) :
    SectionLimit d G (∫ v in sec4 J C.p, g v) :=
  (frozen_limit cg lim).perturb (fun y => (w y).close k cg)

private theorem trace_perturb (lim : TraceAt (near y) H (fun _ => d.region) c)
    (close : ∀ M > 0, ∀ ε > (0:ℝ), ∀ᶠ i in near y,
      IntegrableOn (G i) (box M) ∧ ∀ z ∈ box M, ‖G i z-H i z‖ ≤ ε) :
    TraceAt (near y) G (fun _ => d.region) c := by
  intro M pm
  obtain ⟨int,conv⟩ := lim M pm
  refine ⟨(close M pm 1 one_pos).mono fun _ h => h.1,Metric.tendsto_nhds.mpr ?_⟩
  intro ε pos
  have sm : ∀ᶠ δ : ℝ in 𝓝[>] 0, volume.real (box M)*δ+δ < ε := by
    have ct : Continuous (fun δ : ℝ => volume.real (box M)*δ+δ) := by fun_prop
    exact ct.continuousWithinAt.eventually (gt_mem_nhds (by simpa using pos))
  have pd : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,pδ,lt⟩ := (pd.and sm).exists
  filter_upwards [int,conv.eventually (gt_mem_nhds pδ),close M pm δ pδ] with i hi ci gi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have hf := flat_integrable d.measurable_region c M
  have hd : IntegrableOn (fun _ : Base => δ) (box M) :=
    integrableOn_const (compact_box M).measure_lt_top.ne
  calc
    _ ≤ ∫ z in box M, δ + ‖H i z - flat d.region c z‖ := by
      refine setIntegral_mono_on (gi.1.sub hf).norm (hd.add (hi.sub hf).norm)
        (compact_box M).measurableSet ?_
      intro z hz
      exact (norm_sub_le_norm_sub_add_norm_sub _ (H i z) _).trans (add_le_add (gi.2 z hz) le_rfl)
    _ < ε := by
      have diff : IntegrableOn (fun z => ‖H i z - flat d.region c z‖) (box M) := (hi.sub hf).norm
      rw [integral_add hd diff,setIntegral_const,smul_eq_mul]
      exact lt_trans (add_lt_add_right ci _) lt

/-- In the vertical application the character is fixed only at this y. -/
theorem LocalWeightNear.limit (w : LocalWeightNear J C h l G g y) (k : IsCompact J)
    (cg : Continuous g) (lim : PoleLimits J C h l d) :
    TraceAt (near y) G (fun _ => d.region) (∫ v in sec4 J C.p, g v) := by
  obtain ⟨S,reg,tr⟩ := frozen_limit cg lim
  exact trace_perturb ((tr y).epigraph reg tendsto_fst) (w.close k cg)

def fibreChar (η : Y) (v : Y) : ℂ := Complex.exp (point η 0 v)

theorem fibreChar_continuous (η : Y) : Continuous (fibreChar η) :=
  Complex.continuous_exp.comp (point η 0).continuous

theorem fibreChar_norm (η v : Y) : ‖fibreChar η v‖ = 1 := by
  simp [fibreChar,Complex.norm_exp,point_apply,Complex.mul_re,Complex.mul_im]

theorem LocalWeightNear.fourier {η : Y}
    (w : LocalWeightNear J C h l G (fibreChar η) y) (k : IsCompact J)
    (lim : PoleLimits J C h l d) :
    TraceAt (near y) G (fun _ => d.region) (sectionFourier (sec4 J C.p) η) :=
  w.limit k (fibreChar_continuous η) lim

theorem LocalWeightNear.fourier_lower {η : Y}
    (w : LocalWeightNear J C h l G (fun v => conj (fibreChar η v)) y) (k : IsCompact J)
    (lim : PoleLimits J C h l d) :
    TraceAt (near y) G (fun _ => d.region) (conj (sectionFourier (sec4 J C.p) η)) := by
  have q := w.limit k (Complex.continuous_conj.comp (fibreChar_continuous η)) lim
  change TraceAt (near y) G (fun _ => d.region)
    (∫ v in sec4 J C.p, conj (fibreChar η v)) at q
  rw [integral_conj] at q
  exact q

variable {a b : ℝ} {D U : Ends} {p q ρ : ℂ} {off : ℕ → ℂ} {A B : ℝ → ℂ}

private theorem vertical_average (tr : TraceAt (near y) G (fun _ => d.region) p)
    (phase : ClosedPhase d.domain d.graph) (hb : 0 < b)
    (f : ImproperProfile d.domain d.graph b A) :
    Tendsto (fun w => averaged G b (slope 0 0) (physical b w))
      (windows (near y)) (𝓝 (p * A 0)) := by
  have zero : slope 0 0 = (fun _ => (0:ℝ)) := by ext i; simp [slope]
  have ht : Tendsto (slope 0 0) (near y) (𝓝 0) := by
    rw [zero]
    exact tendsto_const_nhds
  have bd : ∀ i, |slope 0 0 i| ≤ 0 := by simp [zero]
  have scale : Tendsto (physical b) (windows (near y)) (windows (near y)) := by
    intro s hs
    have h : ∀ᶠ R : ℝ in atTop, ∀ᶠ M : ℝ in atTop, ∀ᶠ i in near y, (R,M,i) ∈ s := hs
    exact (tendsto_id.atTop_div_const hb).eventually h
  exact (tr.averaged phase hb f le_rfl bd ht).comp scale

theorem Ends.vertical_limit
    (hp : TraceAt (near y) D.upper (fun _ => d.region) p)
    (hq : TraceAt (near y) D.lower (fun _ => d.region) (conj q))
    (phase : ClosedPhase d.domain d.graph) (ha : 0 < a) (hb : 0 < b)
    (f : ImproperProfile d.domain d.graph a A) (g : ImproperProfile d.domain d.graph b B)
    (ho : Tendsto off atTop (𝓝 ρ)) :
    Tendsto (D.approx 0 a b 0 off) (windows (near y))
      (𝓝 (p * A 0 - ρ * q * conj (B 0) * Complex.exp y.2)) := by
  have v : Tendsto (fun w : Window Input => off w.2.2.1) (windows (near y)) (𝓝 ρ) :=
    ho.comp (tendsto_fst.comp (index_limit (near y)))
  have z : Tendsto (fun w : Window Input => w.2.2.2.2) (windows (near y)) (𝓝 y.2) :=
    continuous_snd.continuousAt.tendsto.comp (tendsto_snd.comp (index_limit (near y)))
  have both : Tendsto (D.approx 0 a b 0 off) (windows (near y))
      (𝓝 (p * A 0 - ρ * conj (conj q * B 0) * Complex.exp y.2)) :=
    (vertical_average hp phase ha f).sub
      ((v.mul (vertical_average hq phase hb g).star).mul
        (Complex.continuous_exp.continuousAt.tendsto.comp z))
  simpa only [map_mul,starRingEnd_self_apply,mul_assoc] using both

variable {K L : Set X₆} {F : CapFrame X₆} {N : NormalSweep K Y ρ}
  {ξ : Y} {P Q R S : Set Y}

/-- This is the conclusion of the physical middle estimate at zero
slope, with the testing direction chosen independently of that slope. -/
def VerticalTails (F : CapFrame X₆) (N : NormalSweep K Y ρ) (L : Set X₆)
    (a : ℝ) (D U : Ends) (off : ℕ → ℂ) (ξ : Y) : Prop :=
  ∀ y, MiddleControl (near y) (fun w : Window Input =>
    let i := w.2.2
    F.pair N L i.1 (F.argument N (fun _ => N.lift ξ) i.1 i.2.1 i.2.2) -
      (D.approx 0 1 a 0 off w,U.approx 0 a 1 0 off w))

theorem vertical_of_traces
    (hP : Body P) (hQ : Body Q) (hR : Body R) (hS : Body S)
    (phase : ClosedPhase d.domain d.graph) (ha : 0 < a)
    (one : ImproperProfile d.domain d.graph 1 A)
    (small : ImproperProfile d.domain d.graph a B)
    (ho : Tendsto off atTop (𝓝 ρ))
    (trace : ∀ y : Point,
      let η := (y.1:ℝ) • ξ
      TraceAt (near y) D.upper (fun _ => d.region) (sectionFourier P η) ∧
      TraceAt (near y) D.lower (fun _ => d.region) (conj (sectionFourier Q η)) ∧
      TraceAt (near y) U.upper (fun _ => d.region) (sectionFourier S (-η)) ∧
      TraceAt (near y) U.lower (fun _ => d.region) (conj (sectionFourier R (-η))))
    (tails : VerticalTails F N L a D U off ξ) :
    VerticalLimits F N L P Q R S (A 0) (B 0) ξ := by
  let Z (y : Point) :=
    (sectionFourier P ((y.1:ℝ) • ξ) * A 0 -
       ρ * sectionFourier Q ((y.1:ℝ) • ξ) * conj (B 0) * Complex.exp y.2,
     sectionFourier S (-((y.1:ℝ) • ξ)) * B 0 -
       ρ * sectionFourier R (-((y.1:ℝ) • ξ)) * conj (A 0) * Complex.exp y.2)
  have cp := continuousOn_univ.mp (section_analytic hP).continuousOn
  have cq := continuousOn_univ.mp (section_analytic hQ).continuousOn
  have cr := continuousOn_univ.mp (section_analytic hR).continuousOn
  have cs := continuousOn_univ.mp (section_analytic hS).continuousOn
  have cz : Continuous Z := by unfold Z; fun_prop
  unfold VerticalLimits CapLimits
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro y
  obtain ⟨p,q,s,r⟩ := trace y
  have main := (Ends.vertical_limit p q phase zero_lt_one ha one small ho).prodMk_nhds
    (Ends.vertical_limit s r phase ha zero_lt_one small one ho)
  have lim : Tendsto (fun i : Input =>
      F.pair N L i.1 (F.argument N (fun _ => N.lift ξ) i.1 i.2.1 i.2.2))
      (near y) (𝓝 (Z y)) := by
    apply remove_windows
    simpa only [sub_add_cancel,zero_add,Z] using (tails y).limit.add main
  have test : Tendsto (fun i : Input => Z i.2) (near y) (𝓝 (Z y)) :=
    cz.continuousAt.tendsto.comp tendsto_snd
  exact (test.prodMk_nhds lim).mono_right (nhds_le_uniformity _)

/-- The two rows can be obtained before the equality of opposite
volumes is known. The fields in the lower positions already contain
the conjugation from the signed cap formula. -/
theorem vertical_of_weights {J' : Set (X × Y)} {C' : ArcChart} {h' l' : ℕ → ℝ}
    (k : IsCompact J) (m : IsCompact J')
    (ka : Body (sec4 J C.p) ∧ PoleLimits J C h l d)
    (kb : Body (sec4 J C'.p) ∧ PoleLimits J C' h' l' d)
    (la : Body (sec4 J' C.p) ∧ PoleLimits J' C h l d)
    (lb : Body (sec4 J' C'.p) ∧ PoleLimits J' C' h' l' d)
    (phase : ClosedPhase d.domain d.graph) (ha : 0 < a)
    (one : ImproperProfile d.domain d.graph 1 A)
    (small : ImproperProfile d.domain d.graph a B)
    (ho : Tendsto off atTop (𝓝 ρ))
    (weight : ∀ y : Point,
      let η := (y.1:ℝ) • ξ
      LocalWeightNear J C h l D.upper (fibreChar η) y ∧
      LocalWeightNear J C' h' l' D.lower (fun v => conj (fibreChar η v)) y ∧
      LocalWeightNear J' C' h' l' U.upper (fibreChar (-η)) y ∧
      LocalWeightNear J' C h l U.lower (fun v => conj (fibreChar (-η) v)) y)
    (tails : VerticalTails F N L a D U off ξ) :
    VerticalLimits F N L (sec4 J C.p) (sec4 J C'.p) (sec4 J' C.p) (sec4 J' C'.p)
      (A 0) (B 0) ξ := by
  refine vertical_of_traces ka.1 kb.1 la.1 lb.1 phase ha one small ho ?_ tails
  intro y
  obtain ⟨p,q,s,r⟩ := weight y
  exact ⟨p.fourier k ka.2,q.fourier_lower k kb.2,s.fourier m lb.2,r.fourier_lower m la.2⟩

/-! Construction of the local weights. The drift may depend on all
three input coordinates. The centre of the row need not be the pole
of the chart used for this end. -/

def driftingEnd (K : Set X₆) (e : Frame) (C : ArcChart) (h l : ℕ → ℝ)
    (v : Input → V) (o : X₆) (c : Input → ℂ) : Field :=
  fun i z =>
    let p := C.fromEnd (l i.1) (h i.1) z
    ∫ t in sec4 (e '' K) p,
      Complex.exp (v i (e.symm (p,t) - o) + c i * (↑(h i.1 * z.2) : ℂ))

theorem driftingEnd_near (k : IsCompact K) (e : Frame) (C : ArcChart)
    (l : ℕ → ℝ) (o : X₆) {c : Input → ℂ} {v : Input → V} {f : V} {η : Y}
    (hv : Tendsto v (near y) (𝓝 f))
    (hf : ∀ x ∈ K, f (x-o) = point η 0 (e x).2)
    (hc : Tendsto (fun i : Input => c i * (h i.1 : ℂ)) (near y) (𝓝 0)) :
    LocalWeightNear (e '' K) C h l (driftingEnd K e C h l v o c) (fibreChar η) y := by
  obtain ⟨M₀,bd⟩ := k.exists_bound_of_continuousOn
    (show ContinuousOn (fun x => x-o) K from (continuous_id.sub continuous_const).continuousOn)
  intro M pm ε pe
  obtain ⟨δ,pδ,small⟩ := Metric.continuousAt_iff.mp
    (Complex.continuous_exp.continuousAt (x := 0)) ε pe
  have tv : Tendsto (fun i => v i - f) (near y) (𝓝 0) := by
    simpa only [sub_self] using hv.sub_const f
  have bound : Tendsto (fun i : Input => ‖v i - f‖*M₀ + ‖c i * (h i.1:ℂ)‖*M)
      (near y) (𝓝 0) := by
    simpa only [norm_zero,zero_mul,add_zero] using
      (tv.norm.mul_const M₀).add (hc.norm.mul_const M)
  filter_upwards [bound.eventually (gt_mem_nhds pδ)] with i hi
  let p := C.fromEnd (l i.1) (h i.1)
  let b (z : Base) := Complex.exp
    (v i (e.symm (p z,0) - o) + c i * (↑(h i.1 * z.2) : ℂ))
  let r (t : Y) := Complex.exp (v i (e.symm (0,t)))
  have cp : Continuous p := C.continuous_fromEnd _ _
  have cb : Continuous b := by unfold b; fun_prop
  have cr : Continuous r := by unfold r; fun_prop
  have factor (z : Base) (t : Y) :
      b z * r t = Complex.exp
        (v i (e.symm (p z,t) - o) + c i * (↑(h i.1 * z.2) : ℂ)) := by
    have split : e.symm (p z,t) - o = (e.symm (p z,0) - o) + e.symm (0,t) := by
      have pair : (p z,t) = ((p z,(0:Y)) + ((0:X),t)) := by
        apply Prod.ext <;> simp
      rw [pair,map_add]
      abel
    unfold b r
    rw [← Complex.exp_add,split,map_add,add_right_comm]
  refine ⟨b,r,cb,cr,?_⟩
  intro z hz
  constructor
  · rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => (factor z t).symm
  intro t ht
  let x := e.symm (p z,t)
  have mem : x ∈ K := by
    change (p z,t) ∈ e '' K at ht
    obtain ⟨a,ha,eq⟩ := ht
    unfold x
    rw [← eq,e.symm_apply_apply]
    exact ha
  have frozen : f (x-o) = point η 0 t := by
    simpa only [x,e.apply_symm_apply] using hf x mem
  let u := (v i - f) (x-o) + c i * (↑(h i.1 * z.2) : ℂ)
  have left : ‖(v i - f) (x-o)‖ ≤ ‖v i - f‖ * M₀ :=
    ((v i - f).le_opNorm _).trans (mul_le_mul_of_nonneg_left (bd _ mem) (norm_nonneg _))
  have right : ‖c i * (↑(h i.1 * z.2) : ℂ)‖ ≤ ‖c i * (h i.1:ℂ)‖ * M := by
    rw [Complex.ofReal_mul,← mul_assoc,norm_mul,Complex.norm_real,Real.norm_of_nonneg hz.2.1]
    exact mul_le_mul_of_nonneg_left hz.2.2 (norm_nonneg _)
  have close := small (show dist u 0 < δ by
    rw [dist_zero_right]
    exact ((norm_add_le _ _).trans (add_le_add left right)).trans_lt hi)
  have eq : b z * r t = Complex.exp u * fibreChar η t := by
    rw [factor,fibreChar,← Complex.exp_add,← frozen]
    congr 1
    change v i (x-o) + _ = (v i (x-o) - f (x-o) + _) + f (x-o)
    abel
  rw [eq,← sub_one_mul,norm_mul,fibreChar_norm,mul_one]
  simpa only [dist_eq_norm,Complex.exp_zero] using close.le

def liftedDrift (v : ℕ → V) (r : X₆) (i : Input) : V :=
  v i.1 + (i.2.1:ℝ) • point r 0

theorem liftedDrift_near (k : IsCompact K) (e : Frame) (C : ArcChart)
    (l : ℕ → ℝ) {o r : X₆} {v : ℕ → V} {c : Input → ℂ}
    (origin : (e o).2 = 0) (lift : ∀ x, ⟪r,x⟫ = ⟪ξ,(e x).2⟫)
    (hv : Tendsto v atTop (𝓝 0))
    (hc : Tendsto (fun i : Input => c i * (h i.1 : ℂ)) (near y) (𝓝 0)) :
    let η := (y.1:ℝ) • ξ
    LocalWeightNear (e '' K) C h l (driftingEnd K e C h l (liftedDrift v r) o c)
      (fibreChar η) y ∧
    LocalWeightNear (e '' K) C h l (driftingEnd K e C h l (-(liftedDrift v r)) o c)
      (fibreChar (-η)) y := by
  let f := (y.1:ℝ) • point r 0
  have test : Tendsto (fun i : Input => (i.2.1:ℝ) • point r 0) (near y) (𝓝 f) :=
    (show Continuous (fun z : Point => (z.1:ℝ) • point r 0) by fun_prop).continuousAt.tendsto.comp
      tendsto_snd
  have small : Tendsto (fun i : Input => v i.1) (near y) (𝓝 0) := hv.comp tendsto_fst
  have lim : Tendsto (liftedDrift v r) (near y) (𝓝 f) := by
    have ht := small.add test
    rw [zero_add] at ht
    exact ht
  have eq (x : X₆) : f (x-o) = point ((y.1:ℝ) • ξ) 0 (e x).2 := by
    have pair : ⟪r,x-o⟫ = ⟪ξ,(e x).2⟫ := by
      rw [lift,map_sub,Prod.snd_sub,origin,sub_zero]
    change (y.1:ℝ) • point r 0 (x-o) = _
    rw [point_apply,point_apply,pair,real_inner_smul_left]
    simp only [inner_zero_left,Complex.ofReal_zero,zero_add,Complex.real_smul,Complex.ofReal_mul]
    ring
  constructor
  · exact driftingEnd_near k e C l o lim (fun x _ => eq x) hc
  refine driftingEnd_near k e C l o lim.neg ?_ hc
  intro x _
  rw [_root_.neg_apply,eq,← _root_.neg_apply,← point_reflect,neg_zero]

def driftingEnds (K : Set X₆) (e : Frame) (C C' : ArcChart) (h l h' l' : ℕ → ℝ)
    (v : Input → V) (o : X₆) (c : Input → ℂ) : Ends :=
  ⟨driftingEnd K e C h l v o c,
    fun i z => conj (driftingEnd K e C' h' l' v o (fun j => -c j) i z)⟩

/-- In the calibrated application c i = i.2.2/H - (w i.1).re.
The lift r may be zero. Taking ξ = r = 0 recovers the horizontal weights. -/
theorem four_drift_weights (k : IsCompact K) (m : IsCompact L) (e : Frame)
    (C C' : ArcChart) (h l h' l' : ℕ → ℝ) (v : ℕ → V) (o o' r : X₆)
    (ξ : Y) (c : Input → ℂ)
    (origin : (e o).2 = 0) (origin' : (e o').2 = 0)
    (lift : ∀ x, ⟪r,x⟫ = ⟪ξ,(e x).2⟫)
    (hv : Tendsto v atTop (𝓝 0))
    (ph : Tendsto h atTop (𝓝 0)) (ph' : Tendsto h' atTop (𝓝 0))
    (hc : ∀ y, ∃ z, Tendsto c (near y) (𝓝 z)) :
    let D := driftingEnds K e C C' h l h' l' (liftedDrift v r) o c
    let U := driftingEnds L e C' C h' l' h l (-(liftedDrift v r)) o' c
    ∀ y : Point,
      let η := (y.1:ℝ) • ξ
      LocalWeightNear (e '' K) C h l D.upper (fibreChar η) y ∧
      LocalWeightNear (e '' K) C' h' l' D.lower (fun t => conj (fibreChar η t)) y ∧
      LocalWeightNear (e '' L) C' h' l' U.upper (fibreChar (-η)) y ∧
      LocalWeightNear (e '' L) C h l U.lower (fun t => conj (fibreChar (-η) t)) y := by
  dsimp only
  intro y
  obtain ⟨z,hz⟩ := hc y
  have shrink {r : ℕ → ℝ} (pr : Tendsto r atTop (𝓝 0)) :
      Tendsto (fun i : Input => (r i.1:ℂ)) (near y) (𝓝 0) := by
    have t : Tendsto (fun i : Input => r i.1) (near y) (𝓝 0) := pr.comp tendsto_fst
    have aux := Complex.continuous_ofReal.continuousAt.tendsto.comp t
    rw [Complex.ofReal_zero] at aux
    exact aux
  have ca := hz.mul (shrink ph)
  have cb := hz.mul (shrink ph')
  have na := hz.neg.mul (shrink ph)
  have nb := hz.neg.mul (shrink ph')
  rw [mul_zero] at ca cb na nb
  exact ⟨(liftedDrift_near k e C l (h := h) (c := c) origin lift hv ca).1,
    (liftedDrift_near k e C' l' (h := h') (c := fun i => -c i) origin lift hv nb).1.conjugate,
    (liftedDrift_near m e C' l' (h := h') (c := c) origin' lift hv cb).2,
    (liftedDrift_near m e C l (h := h) (c := fun i => -c i) origin' lift hv na).2.conjugate⟩

end Matheron.Contact.Tangential
