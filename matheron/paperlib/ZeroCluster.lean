import CutError
import TauCeti.Analysis.Polynomial.RootSum

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open Complex
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {n : ℕ}

def rootTuple (r : Fin n → ℂ) : Sym ℂ n :=
  Sym.mk (↑(List.ofFn r)) (by simp)

/-- A finite cluster at a nonzero root. The labelling needs continuity only
at the centre, where every label has the same value. Only the symmetric
coordinates need be analytic, so ramification is allowed. -/
structure Cluster (x : W) (n : ℕ) where
  center : ℂ
  ne : center ≠ 0
  root : W → Fin n → ℂ
  same : ∀ i, root x i = center
  cont : ∀ i, ContinuousAt (fun y => root y i) x
  coeff : AnalyticAt ℂ (fun y => Sym.coeffEquiv ℂ n (rootTuple (root y))) x

variable {x : W} {b : ℂ} {d : ℝ} {k : ℕ}

theorem Cluster.analytic_sum (C : Cluster x n) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g C.center) :
    AnalyticAt ℂ (fun y => ∑ i, g (C.root y i)) x := by
  let c := fun y => Sym.coeffEquiv ℂ n (rootTuple (C.root y))
  have a := Sym.analyticAt_sum_map_coeffEquiv_symm (c₀ := c x) (g := g) (by
    intro z hz
    rw [← Sym.mem_coe] at hz
    simp [c, rootTuple, List.mem_ofFn] at hz
    obtain ⟨i,rfl⟩ := hz
    rwa [C.same])
  have e := a.comp (show AnalyticAt ℂ c x from C.coeff)
  apply e.congr
  exact Eventually.of_forall fun y => by
    simp only [Function.comp_apply, c, Equiv.symm_apply_apply]
    simp [rootTuple, List.map_ofFn, List.sum_ofFn, Function.comp_def]

def Cluster.trace (C : Cluster x n) (k : ℕ) (b : ℂ) (d : ℝ) (y : W) :=
  ∑ i, cutoff b d (weight k (C.root y i))

theorem Cluster.continuous_trace (C : Cluster x n) (hd : 0 < d) :
    ContinuousAt (C.trace k b d) x := by
  unfold ContinuousAt trace
  apply tendsto_finsetSum
  intro i _
  exact (cutoff_continuous b hd).continuousAt.comp
    (((C.cont i).inv₀ (by rw [C.same]; exact C.ne)).pow k)

theorem Cluster.lower_test (C : Cluster x n) (k : ℕ) (hb : ‖b‖ = 1) (hd : 0 < d) :
    ∃ f : W → ℂ, AnalyticAt ℂ f x ∧ C.trace k b d x = (f x).re ∧
      ∀ᶠ y in 𝓝 x, (f y).re ≤ C.trace k b d y := by
  obtain ⟨h,hh,eq,lo⟩ := cutoff_support hb hd (weight k C.center)
  have a : AnalyticAt ℂ (weight k) C.center := by
    have ne := C.ne
    unfold weight
    fun_prop
  refine ⟨_, C.analytic_sum (hh.comp a), ?_, ?_⟩
  · rw [trace, re_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [C.same]; exact eq
  have p : ∀ᶠ y in 𝓝 x, ∀ i, (h (weight k (C.root y i))).re ≤
      cutoff b d (weight k (C.root y i)) := by
    apply eventually_all.mpr
    intro i
    have l : Tendsto (fun y => C.root y i) (𝓝 x) (𝓝 C.center) := C.same i ▸ (C.cont i).tendsto
    exact (a.continuousAt.tendsto.comp l).eventually lo
  filter_upwards [p] with y hy
  rw [trace, re_sum]
  exact Finset.sum_le_sum fun i _ => hy i

end Matheron.Liu
