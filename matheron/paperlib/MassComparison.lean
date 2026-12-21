import StrictRatio
import SpanComparison

/-! Local comparison of open interval masses, transferred to functions
with controlled supporting slopes. The same scale must work for both
measures at the base point. -/
open Set MeasureTheory Filter Metric
open scoped Topology
noncomputable section
namespace Matheron.Contact.Facet

def gapMass (μ : Measure ℝ) (x y : ℝ) :=
  μ.real (Ioo x y) + μ.real (Ioo y x)

def SlopeControl (μ : Measure ℝ) (f : ℝ → ℝ) (c x : ℝ) : Prop :=
  ∀ δ > 0, ∀ d : ℝ, |d| ≤ δ → ∀ t ∈ Icc (0:ℝ) 1, ∃ m : ℝ,
    LowerLine (fun r => f (x+r*d)) t m ∧ 0 ≤ m ∧
    |d| * gapMass μ x (x+t*d) ≤ (1+δ)*(c*m) ∧ c*m ≤ (1+δ)*(|d| * gapMass μ x (x+t*d))

variable {μ ν : Measure ℝ} {a b k c x : ℝ} {f g : ℝ → ℝ}

theorem SlopeControl.compare (front : SlopeControl μ f c x) (rear : SlopeControl ν g c x)
    (pc : 0 < c) (pk : 0 ≤ k) (kb : k < b)
    (arcs : ∀ᶠ y in 𝓝 x, gapMass ν x y ≤ k * gapMass μ x y) :
    ∀ᶠ y in 𝓝 x, g y - g x ≤ b * (f y - f x) := by
  obtain ⟨r,pr,small⟩ := Metric.eventually_nhds_iff.mp arcs
  have bound : ∀ᶠ δ : ℝ in 𝓝 0, k*(1+δ)^2 < b :=
    (show Continuous (fun d : ℝ => k*(1+d)^2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using kb))
  obtain ⟨δ,pδ,hδ,lt⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    ((bound.filter_mono nhdsWithin_le_nhds).and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pr)))).exists
  filter_upwards [ball_mem_nhds x pδ] with y hy
  let d := y-x
  have hd : |d| ≤ δ := by rw [mem_ball,Real.dist_eq] at hy; exact hy.le
  let F (t : ℝ) := f (x+t*d)
  let G (t : ℝ) := g (x+t*d)
  have res : G 1 - G 0 ≤ b * (F 1 - F 0) := by
    refine compare_increments F G b (pk.trans kb.le) ?_
    intro t ht
    obtain ⟨m,hm,pm,lo,_⟩ := front δ pδ d hd t ht
    obtain ⟨n,hn,_,_,hi⟩ := rear δ pδ d hd t ht
    have close : dist (x+t*d) x < r := by
      rw [Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_nonneg ht.1]
      exact ((mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hd).trans_lt lt
    refine ⟨m,n,hm,hn,le_of_mul_le_mul_left ?_ pc⟩
    calc
      c*n ≤ (1+δ)*(|d| * gapMass ν x (x+t*d)) := hi
      _ ≤ (1+δ)*(|d| * (k * gapMass μ x (x+t*d))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (small close)
          (abs_nonneg _)) (by positivity)
      _ = ((1+δ)*k)*(|d| * gapMass μ x (x+t*d)) := by ring
      _ ≤ ((1+δ)*k)*((1+δ)*(c*m)) := mul_le_mul_of_nonneg_left lo (by positivity)
      _ = c * (k*(1+δ)^2*m) := by ring
      _ ≤ c * (b*m) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ.le pm) pc.le
  simpa [F,G,d] using res

theorem OpenRatio.gap (ratio : OpenRatio μ ν x a) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ y in 𝓝 x, (a-ε) * gapMass μ x y ≤ gapMass ν x y ∧
      gapMass ν x y ≤ (a+ε) * gapMass μ x y := by
  filter_upwards [ratio ε pe] with y h
  unfold gapMass
  constructor <;> linarith only [abs_le.mp h.1,abs_le.mp h.2]

theorem OpenRatio.increments (ratio : OpenRatio μ ν x a) (pa : 0 ≤ a)
    (front : SlopeControl μ f c x) (rear : SlopeControl ν g c x) (pc : 0 < c) :
    (∀ b ∈ Ioo (0:ℝ) a, ∀ᶠ y in 𝓝 x, b * (f y - f x) ≤ g y - g x) ∧
    ∀ b > a, ∀ᶠ y in 𝓝 x, g y - g x ≤ b * (f y - f x) := by
  constructor
  · intro b hb
    let ε := (a-b)/2
    have pe : 0 < ε := half_pos (sub_pos.mpr hb.2)
    have pos : b < a-ε := by unfold ε; linarith [hb.2]
    have p := hb.1.trans pos
    have arc : ∀ᶠ y in 𝓝 x, gapMass μ x y ≤ (a-ε)⁻¹ * gapMass ν x y := by
      filter_upwards [ratio.gap pe] with y h
      exact (le_inv_mul_iff₀ p).mpr h.1
    filter_upwards [rear.compare front pc (inv_nonneg.mpr p.le)
      ((inv_lt_inv₀ p hb.1).mpr pos) arc] with y h
    exact (le_inv_mul_iff₀ hb.1).mp h
  intro b lt
  have pe := half_pos (sub_pos.mpr lt)
  exact front.compare rear pc (add_nonneg pa pe.le) (by linarith)
    ((ratio.gap pe).mono fun _ h => h.2)

end Matheron.Contact.Facet
