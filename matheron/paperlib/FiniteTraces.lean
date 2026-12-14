import HolomorphicGCD

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open Polynomial
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {x : W} {P Q : W → ℂ[X]} {m n j : ℕ}
variable {S : W → Multiset ℂ}

def FiniteTraces (S : W → Multiset ℂ) (x : W) : Prop :=
  ∀ k : ℕ, AnalyticAt ℂ (fun y => ((S y).map (fun z => z^k)).sum) x

theorem FiniteTraces.card (h : FiniteTraces S x) :
    ∀ᶠ y in 𝓝 x, (S y).card = (S x).card := by
  have c : ContinuousAt (fun y => (S y).card) x := by
    apply Nat.isClosedEmbedding_coe_real.isInducing.continuousAt_iff.mpr
    simpa [Function.comp_def] using
      (Complex.continuous_re.continuousAt.comp (h 0).continuousAt)
  exact c.eventually (show ∀ᶠ n in 𝓝 (S x).card, n = (S x).card by simp)

def traceCoeff (S : W → Multiset ℂ) (m : ℕ) (y : W) (i : Fin m) :=
  (-1:ℂ) ^ (m - i.val) * (S y).esymm (m - i.val)

theorem FiniteTraces.coeff (h : FiniteTraces S x) (m : ℕ) :
    AnalyticAt ℂ (traceCoeff S m) x := by
  exact AnalyticAt.pi (f := fun i : Fin m => fun y => traceCoeff S m y i)
    fun i => analyticAt_const.fun_mul
      (TauCeti.analyticAt_esymm_of_forall_analyticAt_sum_map_pow _ fun k _ _ => h k)

omit [NormedAddCommGroup W] [NormedSpace ℂ W] in
theorem traceCoeff_tuple (S : W → Multiset ℂ) (m : ℕ) (y : W) (e : (S y).card = m) :
    ((Sym.coeffEquiv ℂ m).symm (traceCoeff S m y) : Multiset ℂ) = S y := by
  have eq : traceCoeff S m y = Sym.coeffEquiv ℂ m (Sym.mk (S y) e) := by
    funext i
    rw [Sym.coeffEquiv_apply,Sym.coe_mk]
    rfl
  rw [eq,Equiv.symm_apply_apply,Sym.coe_mk]

theorem FiniteTraces.polynomial (h : FiniteTraces S x) :
    ∃ (m : ℕ) (P : W → ℂ[X]), PolyAt P x m ∧ ∀ᶠ y in 𝓝 x, (P y).roots = S y := by
  let d := (S x).card
  refine ⟨d,fun y => Polynomial.monicOfCoeff (traceCoeff S d y), ?_, ?_⟩
  · exact polyAt_monicOfCoeff (fun i y => traceCoeff S d y i)
      (fun i => analyticAt_const.fun_mul
        (TauCeti.analyticAt_esymm_of_forall_analyticAt_sum_map_pow _ fun k _ _ => h k))
  filter_upwards [h.card] with y hy
  rw [← Sym.coeffEquiv_symm_apply]
  exact traceCoeff_tuple S d y hy

theorem roots_continuous {c : W → Fin m → ℂ} (h : AnalyticAt ℂ c x) :
    ContinuousAt (fun y => (Sym.coeffEquiv ℂ m).symm (c y)) x := by
  simpa only [Function.comp_def, Sym.coeffHomeomorph_symm_apply] using
    (Sym.coeffHomeomorph ℂ m).symm.continuous.continuousAt.comp h.continuousAt

theorem PolyAt.tuple (h : PolyAt P x m) :
    ∃ c : W → Fin m → ℂ, AnalyticAt ℂ c x ∧
      ∀ᶠ y in 𝓝 x, ((Sym.coeffEquiv ℂ m).symm (c y) : Multiset ℂ) = (P y).roots := by
  refine ⟨fun y i => (P y).coeff i, AnalyticAt.pi
    (f := fun i : Fin m => fun y => (P y).coeff i) (fun i => h.coeff i), ?_⟩
  filter_upwards [h.fixed] with y hy
  exact Sym.coeffEquiv_symm_coeff_of_monic hy.1 hy.2

theorem PolyAt.filtered (h : PolyAt P x m) {U : Set ℂ} [DecidablePred (· ∈ U)]
    (sep : ∀ a ∈ (P x).roots, a ∉ frontier U) :
    FiniteTraces (fun y => (P y).roots.filter (· ∈ U)) x := by
  obtain ⟨c,ac,ec⟩ := h.tuple
  intro k
  have a := Sym.analyticAt_sum_map_filter_coeffEquiv_symm (c₀ := c x)
    (g := fun z => z^k) (U := U) (by
      intro z hz
      rw [← Sym.mem_coe,ec.self_of_nhds] at hz
      exact sep z hz) (fun _ _ _ => by fun_prop)
  apply (a.comp ac).congr
  filter_upwards [ec] with y ey
  simp only [Function.comp_apply,ey]

end Matheron.Liu
