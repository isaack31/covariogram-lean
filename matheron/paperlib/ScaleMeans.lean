import Scaling

open Filter Set Metric MeasureTheory
open scoped Topology NNReal RealInnerProductSpace
noncomputable section
namespace Matheron

/-- An arithmetic mean of finitely many strictly positive dilations. -/
structure Scales where
  len : ℕ
  nonzero : 0 < len
  t : ℕ → ℝ
  pos : ∀ i, 0 < t i

namespace Scales

variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

def avg (s : Scales) (f : ℝ → X) : X :=
  (s.len : ℝ)⁻¹ • ∑ i ∈ Finset.range s.len, f (s.t i)

theorem const (s : Scales) (x : X) : s.avg (fun _ => x) = x := by
  have pn : (s.len : ℝ) ≠ 0 := by exact_mod_cast s.nonzero.ne'
  rw [avg, Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ pn]

theorem map (s : Scales) (l : X →ₗ[ℝ] Y) (f : ℝ → X) :
    l (s.avg f) = s.avg (fun t => l (f t)) := by
  simp only [avg,map_smul,map_sum]

theorem add (s : Scales) (f g : ℝ → X) :
    s.avg (fun t => f t + g t) = s.avg f + s.avg g := by
  simp only [avg,Finset.sum_add_distrib,smul_add]

theorem sub (s : Scales) (f g : ℝ → X) :
    s.avg (fun t => f t - g t) = s.avg f - s.avg g := by
  simp only [avg,Finset.sum_sub_distrib,smul_sub]

theorem mul (s : Scales) (r : ℝ) (f : ℝ → ℝ) :
    s.avg (fun t => r * f t) = r * s.avg f := by
  simp only [avg,← Finset.mul_sum,smul_eq_mul,mul_left_comm]

theorem mono (s : Scales) {f g : ℝ → ℝ}
    (h : ∀ i < s.len, f (s.t i) ≤ g (s.t i)) : s.avg f ≤ s.avg g := by
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)

theorem congr (s : Scales) {f g : ℝ → X} (h : ∀ t, 0 < t → f t = g t) :
    s.avg f = s.avg g := by
  unfold avg
  rw [Finset.sum_congr rfl fun i _ => h _ (s.pos i)]

def Escapes (s : ℕ → Scales) : Prop :=
  ∀ R : ℝ, ∀ᶠ n in atTop, ∀ i < (s n).len, R ≤ (s n).t i

theorem Escapes.comp {s : ℕ → Scales} (hs : Escapes s) {k : ℕ → ℕ} (hk : StrictMono k) :
    Escapes (s ∘ k) := fun R => hk.tendsto_atTop.eventually (hs R)

theorem Escapes.limit {s : ℕ → Scales} (hs : Escapes s) {f : ℝ → ℝ} {a : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) : Tendsto (fun n => (s n).avg f) atTop (𝓝 a) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨b,lb,ba⟩ := exists_between hl
    obtain ⟨R,hR⟩ := eventually_atTop.1 (hf.eventually (le_mem_nhds ba))
    filter_upwards [hs R] with n hn
    apply lb.trans_le
    rw [← (s n).const b]
    exact (s n).mono fun i hi => hR _ (hn i hi)
  · intro r hr
    obtain ⟨b,ab,br⟩ := exists_between hr
    obtain ⟨R,hR⟩ := eventually_atTop.1 (hf.eventually (ge_mem_nhds ab))
    filter_upwards [hs R] with n hn
    apply lt_of_le_of_lt _ br
    rw [← (s n).const b]
    exact (s n).mono fun i hi => hR _ (hn i hi)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Average the ordinary normalized real logarithms. -/
def rate (s : Scales) (F : C(E,ℝ)) : C(E,ℝ) := s.avg (rescale F 0)

theorem rate_apply (s : Scales) (F : C(E,ℝ)) (x : E) :
    s.rate F x = s.avg (fun t => (F (t • x) - F 0) / t) := by
  simp [rate,avg,rescale,div_eq_inv_mul]

theorem rate_add (s : Scales) (F G : C(E,ℝ)) : s.rate (F + G) = s.rate F + s.rate G := by
  ext x
  simp only [ContinuousMap.add_apply,rate_apply,← s.add]
  apply s.congr
  intro t _
  ring

theorem rate_sub (s : Scales) (F G : C(E,ℝ)) : s.rate (F - G) = s.rate F - s.rate G := by
  ext x
  simp only [ContinuousMap.sub_apply,rate_apply,← s.sub]
  apply s.congr
  intro t _
  ring

theorem rate_reflect (s : Scales) (F : C(E,ℝ)) : s.rate (reflect F) = reflect (s.rate F) := by
  ext x
  simp [rate_apply]

end Scales
end Matheron
