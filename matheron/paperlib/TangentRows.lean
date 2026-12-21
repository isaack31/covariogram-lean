import MiddleControl
import ImproperEnds

/-! Reconstruction of the two tangent rows. The inputs separate convergence
in mean on bounded boxes from control of the discarded part of the body. -/
open Set MeasureTheory Filter
open scoped unitInterval ComplexConjugate Topology
noncomputable section
namespace Matheron.Contact.Tangential

abbrev Point := I × ℂ
abbrev Input := ℕ × Point
abbrev Field := Input → Density

def near (y : Point) : Filter Input := (atTop : Filter ℕ) ×ˢ 𝓝 y

/-- A moving normal can leave a small initial tangential slope. It
affects the cuts at finite index, even though its limit is zero. -/
def slope (δ : ℕ → ℝ) (t : ℝ) (i : Input) := δ i.1 + (i.2.1:ℝ)*t

variable {δ : ℕ → ℝ}

/-- After rescaling, S is the projected body at this end. The mean is
taken before multiplication by the rapidly oscillating phase. -/
def SectionLimit (d : ChordSides) (G : Field) (c : ℂ) : Prop :=
  ∃ S : ℕ → Set Base, RegionLimit S d ∧ ∀ y, TraceAt (near y) G (fun i => S i.1) c

variable {d : ChordSides} {G : Field} {c : ℂ} {b : ℝ} {A : ℝ → ℂ}

theorem SectionLimit.limit (h : SectionLimit d G c)
    (phase : ClosedPhase d.domain d.graph) (hb : 0 < b)
    (f : ImproperProfile d.domain d.graph b A)
    (hδ : Tendsto δ atTop (𝓝 0)) (t : ℝ) (y : Point) :
    Tendsto (averaged G b (slope δ t)) (windows (near y)) (𝓝 (c * A ((y.1:ℝ)*t))) := by
  obtain ⟨S,hS,tr⟩ := h
  have path : Tendsto (fun i : Input => (i.2.1:ℝ)*t) (near y) (𝓝 ((y.1:ℝ)*t)) :=
    (show Continuous (fun z : Point => (z.1:ℝ)*t) by fun_prop).continuousAt.tendsto.comp tendsto_snd
  have ht : Tendsto (slope δ t) (near y) (𝓝 ((y.1:ℝ)*t)) := by
    have f : Tendsto (fun i : Input => δ i.1) (near y) (𝓝 0) := hδ.comp tendsto_fst
    have e := f.add path
    rw [zero_add] at e
    exact e
  obtain ⟨B,hB⟩ := (Metric.isBounded_range_of_tendsto δ hδ).exists_norm_le
  have pos := (norm_nonneg _).trans (hB _ (mem_range_self 0))
  have bd (i : Input) : |slope δ t i| ≤ B + |t| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (Real.norm_eq_abs _).ge.trans (hB _ (mem_range_self i.1))
    rw [abs_mul,abs_of_nonneg i.2.1.2.1]
    exact mul_le_of_le_one_left (abs_nonneg _) i.2.1.2.2
  exact ((tr y).epigraph hS tendsto_fst).averaged phase hb f (add_nonneg pos (abs_nonneg _)) bd ht

/-- One row has two ends. Store the conjugate density at the lower end
so that both integrals use the same sign of the oscillatory phase. -/
structure Ends where
  upper : Field
  lower : Field

/-- Use the same physical depths R and R+π at the four ends.
The lower end coordinates have already been divided by the end scale. -/
def physical (b : ℝ) (w : Window Input) : Window Input := (w.1/b,w.2)

private theorem physical_limit (hb : 0 < b) (y : Point) :
    Tendsto (physical b) (windows (near y)) (windows (near y)) := by
  intro s hs
  have h : ∀ᶠ R : ℝ in atTop, ∀ᶠ M : ℝ in atTop, ∀ᶠ i in near y, (R,M,i) ∈ s := hs
  exact (tendsto_id.atTop_div_const hb).eventually h

def Ends.approx (D : Ends) (δ : ℕ → ℝ) (k b t : ℝ) (offset : ℕ → ℂ) (w : Window Input) :=
  averaged D.upper k (slope δ t) (physical k w) -
    offset w.2.2.1 * conj (averaged D.lower b (slope δ t) (physical b w)) * Complex.exp w.2.2.2.2

private theorem combine {l : Filter (Window Input)} {a b : Window Input → ℂ}
    {x y ρ z : ℂ} {u : ℕ → ℂ}
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y))
    (hu : Tendsto (fun w : Window Input => u w.2.2.1) l (𝓝 ρ))
    (hz : Tendsto (fun w : Window Input => w.2.2.2.2) l (𝓝 z)) :
    Tendsto (fun w => a w - u w.2.2.1 * conj (b w) * Complex.exp w.2.2.2.2)
      l (𝓝 (x - ρ * conj y * Complex.exp z)) :=
  ha.sub ((hu.mul hb.star).mul (Complex.continuous_exp.continuousAt.tendsto.comp hz))

theorem Ends.limit {D : Ends} {p q ρ : ℂ} {u : ℕ → ℂ} {k : ℝ} {B : ℝ → ℂ}
    (hp : SectionLimit d D.upper p) (hq : SectionLimit d D.lower (conj q))
    (phase : ClosedPhase d.domain d.graph) (hk : 0 < k) (hb : 0 < b)
    (f : ImproperProfile d.domain d.graph k A) (g : ImproperProfile d.domain d.graph b B)
    (hu : Tendsto u atTop (𝓝 ρ)) (hδ : Tendsto δ atTop (𝓝 0)) (t : ℝ) (y : Point) :
    Tendsto (D.approx δ k b t u) (windows (near y))
      (𝓝 (p * A ((y.1:ℝ)*t) - ρ * q * conj (B ((y.1:ℝ)*t)) * Complex.exp y.2)) := by
  have v : Tendsto (fun w : Window Input => u w.2.2.1) (windows (near y)) (𝓝 ρ) :=
    hu.comp (tendsto_fst.comp (index_limit (near y)))
  have z : Tendsto (fun w : Window Input => w.2.2.2.2) (windows (near y)) (𝓝 y.2) :=
    continuous_snd.continuousAt.tendsto.comp (tendsto_snd.comp (index_limit (near y)))
  unfold Ends.approx
  simpa only [Function.comp_def,map_mul,starRingEnd_self_apply,mul_assoc] using
    combine ((hp.limit phase hk f hδ t y).comp (physical_limit hk y))
      ((hq.limit phase hb g hδ t y).comp (physical_limit hb y)) v z

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K L : Set X} {ρ : ℂ} {N : NormalSweep K E ρ} {F : CapFrame X}

/-- For one segment, the omitted part of each row must be the mean of
the two inclined slabs in a chart with a common section bound. -/
structure CapApproximation (F : CapFrame X) (N : NormalSweep K E ρ) (L : Set X)
    (d : ChordSides) (a t : ℝ) (p q r s : ℂ) where
  drift : ℕ → ℝ
  drift_limit : Tendsto drift atTop (𝓝 0)
  first : Ends
  second : Ends
  offset : ℕ → ℂ
  offset_limit : Tendsto offset atTop (𝓝 ρ)
  top : SectionLimit d first.upper p
  bottom : SectionLimit d first.lower (conj q)
  reflectedTop : SectionLimit d second.upper s
  reflectedBottom : SectionLimit d second.lower (conj r)
  tails : ∀ y, MiddleControl (near y) (fun w : Window Input =>
    let i := w.2.2
    F.pair N L i.1 (F.argument N (fun j => t • F.tangent j) i.1 i.2.1 i.2.2) -
      (first.approx drift 1 a t offset w,second.approx drift a 1 t offset w))

theorem CapApproximation.limits {a t : ℝ} {p q r s : ℂ} {B : ℝ → ℂ}
    (D : CapApproximation F N L d a t p q r s) (phase : ClosedPhase d.domain d.graph)
    (ha : 0 < a) (one : ImproperProfile d.domain d.graph 1 A)
    (small : ImproperProfile d.domain d.graph a B) :
    CapLimits F N L (fun j => t • F.tangent j)
      (fun _ => p) (fun _ => q) (fun _ => r) (fun _ => s)
      (fun u => A ((u:ℝ)*t)) (fun u => B ((u:ℝ)*t)) := by
  let V (y : Point) :=
    (p * A ((y.1:ℝ)*t) - ρ*q*conj (B ((y.1:ℝ)*t)) * Complex.exp y.2,
     s * B ((y.1:ℝ)*t) - ρ*r*conj (A ((y.1:ℝ)*t)) * Complex.exp y.2)
  have ca := phase.continuous_profile zero_lt_one one
  have cb := phase.continuous_profile ha small
  have cv : Continuous V := by unfold V; fun_prop
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro y
  have main := (Ends.limit D.top D.bottom phase zero_lt_one ha one small D.offset_limit D.drift_limit t y).prodMk_nhds
    (Ends.limit D.reflectedTop D.reflectedBottom phase ha zero_lt_one small one D.offset_limit D.drift_limit t y)
  have lim : Tendsto (fun i : Input =>
      F.pair N L i.1 (F.argument N (fun j => t • F.tangent j) i.1 i.2.1 i.2.2))
      (near y) (𝓝 (V y)) := by
    apply remove_windows
    simpa only [sub_add_cancel,zero_add,V] using (D.tails y).limit.add main
  have test : Tendsto (fun i : Input => V i.2) (near y) (𝓝 (V y)) :=
    cv.continuousAt.tendsto.comp tendsto_snd
  exact (test.prodMk_nhds lim).mono_right (nhds_le_uniformity _)

end Matheron.Contact.Tangential
