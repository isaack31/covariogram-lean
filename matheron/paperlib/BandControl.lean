import OrderedMeans
import OpenSections

/-! Transfer from dates, angular witnesses and actual disk counts to the
block estimate. A group can contain any nonempty finite set of dates.
Its extremizing dates need not be consecutive. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Matheron.Contact

structure Band (N : ℂ → ℝ → ℝ) (ε : ℝ) where
  level : ℕ
  dates : Finset ℕ
  ne : dates.Nonempty
  y : ℂ
  left : ℝ
  right : ℝ
  q : ℕ
  low : circleCount N ε y left q
  high : circleCount N ε y right q
  gap : ℝ
  pos : 0 < gap
  start : ∀ n ∈ dates, gap ≤ (n:ℝ) - left
  finish : ∀ n ∈ dates, gap ≤ right - ((n+1:ℕ):ℝ)

variable {N : ℂ → ℝ → ℝ} {ε : ℝ}

def stableAt (N : ℂ → ℝ → ℝ) (ε : ℝ) (x : ℂ) (n : ℕ) :=
  ∃ q, circleCount N ε x n q ∧ circleCount N ε x (n+1:ℕ) q

/-- Near and far estimates on the actual radii at a pair of dates. -/
def WindowBounds (ε : ℝ) (E : Set (ℂ × (ℂ ⊕ Unit))) (A B : ℝ≥0∞)
    (x y : ℂ) (t u d : ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ radiusAt ε t ≤ R ∧ radiusAt ε u ≤ R ∧ dist x y ≤ R ∧
    (∀ w : ℂ, dist x w < 2 * R → (x,Sum.inl w) ∈ E) ∧
    ENNReal.ofReal ((|t-u| + Real.log (1 + dist x y /
      min (radiusAt ε t) (radiusAt ε u))) / d) ≤ A ∧
    ENNReal.ofReal (dist x y / R / d) ≤ B

theorem WindowBounds.enlarge {E F : Set (ℂ × (ℂ ⊕ Unit))} {A B : ℝ≥0∞}
    {x y : ℂ} {t u d : ℝ} (h : WindowBounds ε E A B x y t u d)
    (inc : ∀ w ∈ interior {w : ℂ | (x,Sum.inl w) ∈ E}, (x,Sum.inl w) ∈ F) :
    WindowBounds ε F A B x y t u d := by
  obtain ⟨R,p,l,r,b,near,a,c⟩ := h
  refine ⟨R,p,l,r,b,?_,a,c⟩
  intro w hw
  apply inc
  have sub : Metric.ball x (2*R) ⊆ {w : ℂ | (x,Sum.inl w) ∈ E} :=
    fun z hz => near z (by rwa [Metric.mem_ball,dist_comm] at hz)
  exact interior_maximal sub Metric.isOpen_ball (Metric.mem_ball.mpr (by rwa [dist_comm]))

/-- These conditions make no reference to the unknown pole measures,
thresholds, or extremizing dates. The bounds on the sections of E
use outer measure. No joint measurability is required. -/
def ScheduleWith (N : ℂ → ℝ → ℝ) (μ : Measure ℂ) (ε C ρ : ℝ)
    (levelTest : ℂ → ℕ → Set (Band N ε) → Prop) : Prop :=
  ∀ J : ℕ, ∃ (a : ℕ) (G : ℂ → Set (Band N ε)),
    (∀ᵐ x ∂μ, (∀ n, a ≤ n → stableAt N ε x n ∨
      ∃ b ∈ G x, J ≤ b.level ∧ n ∈ b.dates) ∧
      ∀ j, J ≤ j → levelTest x j {b ∈ G x | b.level = j}) ∧
    ∀ j, J ≤ j → ∃ (E : Set (ℂ × (ℂ ⊕ Unit))) (A B m : ℝ≥0∞),
      (∀ w, μ {x | (x,w) ∈ E} ≤ m) ∧ B ≤ A ∧
      A * m + B ≤ envelope C ρ j ∧
      ∀ x, ∀ b ∈ G x, b.level = j → ∀ n ∈ b.dates,
        WindowBounds ε E A B x b.y n b.left b.gap ∧
        WindowBounds ε E A B x b.y (n+1:ℕ) b.right b.gap

def BandSchedule (N : ℂ → ℝ → ℝ) (μ : Measure ℂ) (ε : ℝ) (c : ℕ) (C ρ : ℝ) : Prop :=
  ScheduleWith N μ ε C ρ fun _ j S => ∃ T : Finset (Band N ε), T.card ≤ c*(j+1) ∧ S ⊆ ↑T

variable (P : PoleModel N) (bd : LocallyBoundedCount N) (he : 0 < ε)
include P bd he

def PoleModel.sample (P : PoleModel N) (bd : LocallyBoundedCount N) (he : 0 < ε)
    (x : ℂ) (t : ℝ) : Sample :=
  ⟨P.mean ε x t,t,P.count ε x t,P.cut bd he x t⟩

theorem PoleModel.window {x y : ℂ} {t u d : ℝ}
    {E : Set (ℂ × (ℂ ⊕ Unit))} {A B : ℝ≥0∞}
    (h : WindowBounds ε E A B x y t u d) :
    WindowPair P.ν P.a ε E A B x d (P.sample bd he x t) (P.sample bd he y u) := by
  obtain ⟨R,p,b⟩ := h
  exact ⟨y,R,p,fun _ => rfl,fun _ => rfl,b⟩

theorem PoleModel.control {μ : Measure ℂ} [IsProbabilityMeasure μ] {D : ℝ} (bounded : ∀ᵐ x ∂μ, ‖x‖ ≤ D)
    {c : ℕ} {C ρ : ℝ} (sched : BandSchedule N μ ε c C ρ) :
    ComparisonControl μ (radialCount P.ν P.a ε) P.ν c C ρ := by
  classical
  intro J
  obtain ⟨a,G,cover,major⟩ := sched J
  obtain ⟨k,cross⟩ := P.uniform_crossing bd he D a
  let M := radialCount P.ν P.a ε
  choose i hi lo using fun (x : ℂ) (b : Band N ε) =>
    Finset.exists_min_image b.dates (M x) b.ne
  choose j hj up using fun (x : ℂ) (b : Band N ε) =>
    Finset.exists_max_image b.dates (fun n => M x (n+1)) b.ne
  let cmp (x : ℂ) (b : Band N ε) : Comparison :=
    ⟨b.level,P.sample bd he x (i x b),P.sample bd he x (j x b + 1:ℕ),
      P.sample bd he b.y b.left,P.sample bd he b.y b.right,
      (P.count_eq bd he b.low).trans (P.count_eq bd he b.high).symm,
      b.gap,b.pos,b.start _ (hi x b),b.finish _ (hj x b)⟩
  refine ⟨a,k+1,fun x => cmp x '' G x,?_,?_⟩
  · filter_upwards [cover,bounded] with x hx bx
    refine ⟨?_,?_,?_⟩
    · exact lt_of_not_ge (fun h => (cross x bx).not_ge ((P.cut bd he x a k).mpr h))
    · intro n hn jump
      rcases hx.1 n hn with ⟨q,left,right⟩ | ⟨b,hb,level,mem⟩
      · exact (jump.ne ((P.count_eq bd he left).trans (P.count_eq bd he right).symm)).elim
      · exact ⟨cmp x b,⟨b,hb,rfl⟩,level,lo x b n mem,up x b n mem⟩
    · intro S sub l
      by_cases good : J ≤ l
      · obtain ⟨T,small,all⟩ := hx.2 l good
        refine (Finset.card_le_card (t := T.image (cmp x)) ?_).trans
          (Finset.card_image_le.trans small)
        intro b hb
        obtain ⟨bs,eq⟩ := Finset.mem_filter.mp hb
        obtain ⟨u,hu,rfl⟩ := (sub b bs).1
        exact Finset.mem_image.mpr ⟨u,all ⟨hu,eq⟩,rfl⟩
      · have empty : S.filter (fun b => b.level = l) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro b hb
          obtain ⟨bs,eq⟩ := Finset.mem_filter.mp hb
          exact good (eq ▸ (sub b bs).2)
        rw [empty,Finset.card_empty]
        exact Nat.zero_le _
  · intro l hl
    obtain ⟨E,A,B,m,small,le,cost,bounds⟩ := major l hl
    obtain ⟨H,meas,smallH,inc⟩ := open_section_hull small
    apply controlled_level (a := P.a) P.mass he meas smallH le cost
    rintro x _ ⟨b,hb,rfl⟩ eq
    exact ⟨P.window bd he ((bounds x b hb eq _ (hi x b)).1.enlarge (inc x)),
      P.window bd he ((bounds x b hb eq _ (hj x b)).2.enlarge (inc x))⟩

end Matheron.Contact
