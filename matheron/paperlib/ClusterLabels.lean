import FiniteTraces

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open Polynomial
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {x : W} {P Q : W → ℂ[X]} {m n j : ℕ}
variable {S : W → Multiset ℂ}

theorem tuple_mem {n : ℕ} (f : Fin n → ℂ) (i : Fin n) : f i ∈ Sym.ofFn f := by
  rw [← Sym.mem_coe,Sym.coe_ofFn]
  simp only [Multiset.mem_coe,List.mem_ofFn]
  exact ⟨i,rfl⟩

/-- At a collision every labelling is continuous at the collision point.
Only the elementary symmetric coordinates enter the analytic assertion. -/
theorem FiniteTraces.cluster (h : FiniteTraces S x)
    {w : ℂ} (hw : w ≠ 0) (single : ∀ a ∈ S x, a = w) :
    ∃ C : Cluster x (S x).card, ∀ᶠ y in 𝓝 x, ∀ φ : ℂ → ℝ,
      ∑ i, φ (C.root y i) = ((S y).map φ).sum := by
  let d := (S x).card
  let c := traceCoeff S d
  let s := fun y => (Sym.coeffEquiv ℂ d).symm (c y)
  have e : ∀ᶠ y in 𝓝 x, (s y : Multiset ℂ) = S y :=
    h.card.mono fun y hy => traceCoeff_tuple S d y hy
  choose r hr using fun y => Sym.ofFn_surjective (s y)
  have tr (y : W) : rootTuple (r y) = s y := by
    rw [← hr y, ← Sym.coe_inj,Sym.coe_ofFn]
    rfl
  have one (z : ℂ) (hz : z ∈ s x) : z = w :=
    single z (by rw [← e.self_of_nhds]; exact Sym.mem_coe.mpr hz)
  have same (i : Fin d) : r x i = w := one _ (by rw [← hr x]; exact tuple_mem _ _)
  have cont (i : Fin d) : ContinuousAt (fun y => r y i) x := by
    rw [Metric.continuousAt_iff']
    intro ε hε
    have H := (roots_continuous (h.coeff d)).eventually
      ((Sym.isOpen_setOf_forall_mem (n := d) (isOpen_ball (x := w) (ε := ε))).eventually_mem
        (show s x ∈ {t : Sym ℂ d | ∀ z ∈ t, z ∈ ball w ε} from fun z hz => by
          rw [one z hz]; exact mem_ball_self hε))
    filter_upwards [H] with y hy
    rw [same]
    exact hy (r y i) (show r y i ∈ s y by rw [← hr y]; exact tuple_mem _ _)
  have coeff : AnalyticAt ℂ (fun y => Sym.coeffEquiv ℂ d (rootTuple (r y))) x := by
    apply (h.coeff d).congr
    exact Eventually.of_forall fun y => by dsimp only; rw [tr]; exact ((Sym.coeffEquiv ℂ d).apply_symm_apply _).symm
  refine ⟨⟨w,hw,r,same,cont,coeff⟩,?_⟩
  filter_upwards [e] with y hy φ
  rw [← hy,← hr y, Sym.coe_ofFn]
  simp [List.map_ofFn,List.sum_ofFn,Function.comp_def]
  rfl

theorem PolyAt.confined (h : PolyAt P x m) {U : Set ℂ} (ho : IsOpen U)
    (hu : ∀ a ∈ (P x).roots, a ∈ U) :
    ∀ᶠ y in 𝓝 x, ∀ a ∈ (P y).roots, a ∈ U := by
  obtain ⟨c,ac,ec⟩ := h.tuple
  have ht := (roots_continuous ac).eventually
    ((Sym.isOpen_setOf_forall_mem (n := m) ho).eventually_mem
      (show (Sym.coeffEquiv ℂ m).symm (c x) ∈ {t : Sym ℂ m | ∀ z ∈ t, z ∈ U}
        from fun z hz => hu z (by rw [← ec.self_of_nhds]; exact Sym.mem_coe.mpr hz)))
  filter_upwards [ht, ec] with y hy ey a ha
  exact hy a (Sym.mem_coe.mp (by rwa [ey]))

end Matheron.Liu
