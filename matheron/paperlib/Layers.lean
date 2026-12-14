import Strips
import Kernel

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
open Tails
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "P" => V × ℝ

theorem Tails.Strip.add {μ ν : Measure P} (s : Strip μ) (r : Strip ν) :
    Strip (μ + ν) := by
  refine ⟨ae_add_measure_iff.mpr ⟨s.valid, r.valid⟩, ?_, ?_⟩
  · rw [Measure.map_add μ ν (show Measurable (fun p : P => (-p.1,p.2)) by fun_prop), s.even, r.even]
  · obtain ⟨A, af, a⟩ := s.bound
    obtain ⟨B, bf, b⟩ := r.bound
    refine ⟨A+B, ENNReal.add_lt_top.mpr ⟨af,bf⟩, fun T ht => ?_⟩
    rw [add_mul]
    exact add_le_add (a T ht) (b T ht)

/-- A signed vector measure encoded coordinate by coordinate. Each
coordinate is even in the normal and locally finite on finite strips.
The positive parts need not be mutually singular. -/
structure LayerTrace (n : ℕ) where
  pos : Fin n → Measure (EuclideanSpace ℝ (Fin n) × ℝ)
  neg : Fin n → Measure (EuclideanSpace ℝ (Fin n) × ℝ)
  upper : ∀ i, Strip (pos i)
  lower : ∀ i, Strip (neg i)

def layerTest (b : Cutoff) (ψ : C(V,ℝ)) (i : Fin n) (p : P) :=
  depthKernel b p.2 * ψ p.1 * p.1 i

def LayerTrace.Tests (M : LayerTrace n) (b : Cutoff) (ψ : C(V,ℝ)) : Prop :=
  ∀ i, Integrable (layerTest b ψ i) (M.pos i) ∧ Integrable (layerTest b ψ i) (M.neg i)

def LayerTrace.eval (M : LayerTrace n) (b : Cutoff) (ψ : C(V,ℝ)) :=
  ∑ i, ((∫ p, layerTest b ψ i p ∂M.pos i) - ∫ p, layerTest b ψ i p ∂M.neg i)

/-- The only comparison between the traces is the exit identity on
windows of depth strictly smaller than the absolute scalar projection. -/
def LayerTrace.Matching (M N : LayerTrace n) : Prop :=
  ∀ i v, M.pos i (window v) + N.neg i (window v) = N.pos i (window v) + M.neg i (window v)

theorem LayerTrace.Matching.eval_eq {M N : LayerTrace n} (h : M.Matching N)
    {b : Cutoff} {ψ : C(V,ℝ)} (m : M.Tests b ψ) (k : N.Tests b ψ) :
    M.eval b ψ = N.eval b ψ := by
  apply Finset.sum_congr rfl
  intro i _
  have eq : M.pos i + N.neg i = N.pos i + M.neg i :=
    ((M.upper i).add (N.lower i)).ext ((N.upper i).add (M.lower i)) (fun v => h i v)
  have both := congrArg (fun μ => ∫ p, layerTest b ψ i p ∂μ) eq
  rw [integral_add_measure (m i).1 (k i).2, integral_add_measure (k i).1 (m i).2] at both
  exact sub_eq_sub_iff_add_eq_add.mpr both

/-- All scales are tested through one extracted pair of traces, with
no a priori equality on smooth kernels. The limit on the first body
and the representation on the other body are separate hypotheses. -/
def LayerLimits {K : Set V} (hK : Body K) (μ ν : Measure V)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (D : C(V,V)) : Prop :=
  ∀ t : ℕ → ℝ, Tendsto t atTop atTop → ∃ (j : ℕ → ℕ) (M N : LayerTrace n),
    StrictMono j ∧ M.Matching N ∧
    ∀ b : Cutoff, b.rOut < 1 / 2 → ∀ ψ : C(V,ℝ), Antisymmetric ψ →
      M.Tests b ψ ∧ N.Tests b ψ ∧
      Tendsto (fun k => ∫ u in sphere (0 : V) 1, ψ u *
        (∫ s in Ioi (0 : ℝ), depthKernel (fun r => b r * ⟪D (t (j k) • (r • u)),u⟫) s) ∂ν)
        atTop (𝓝 (M.eval b ψ)) ∧
      N.eval b ψ = (∫ s in Ioi (0 : ℝ), depthKernel b s) * areaTest μ (ψ * hK.support 0)

theorem LayerLimits.smooth {K : Set V} {hK : Body K} {μ ν : Measure V}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {D : C(V,V)} (h : LayerLimits hK μ ν D) :
    SmoothTests hK μ ν D := by
  intro b hb ψ odd
  apply tendsto_of_subseq_tendsto
  intro t ht
  obtain ⟨j,M,N,_,matching,tests⟩ := h t ht
  obtain ⟨m,k,conv,model⟩ := tests b hb ψ odd
  rw [matching.eval_eq m k, model, depth_cutoff] at conv
  simp_rw [depth_radial] at conv
  exact ⟨j,conv⟩

end Matheron
