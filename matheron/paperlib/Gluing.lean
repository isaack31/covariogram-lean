import DiskType
import LineFactors

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
namespace Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
local notation "V" => E →L[ℝ] ℂ

/-! Assembly in several variables. The hypothesis on the two *fixed*
canonical products is imposed only on a dense set of lines.
No equality with the fibrewise minimum is imposed on exceptional lines. -/

/-- The remaining simultaneous extension and real-ray estimates.
The uncorrected products do not include a phase or a volume factor. -/
structure Coherent (K L : Set E) (D J : V → ℂ) : Prop where
  analyticD : AnalyticOnNhd ℂ D univ
  analyticJ : AnalyticOnNhd ℂ J univ
  lines : ∃ S : Set V, Dense S ∧ (∀ v ∈ S, bar v ∈ S) ∧
    ∀ v ∈ S, ∀ t : ℂ, D (t • v) = first K L v t ∧ J (t • v) = second K L v t
  estimate : ∃ R : ℝ, 0 ≤ R ∧ RealType D R ∧ RealType J R

/-- Liu, Lu, Sun and Yang (3.1), in the Fourier-Laplace dual. -/
structure Factorization (K L : Set E) (A B : V → ℂ) : Prop where
  analyticA : AnalyticOnNhd ℂ A univ
  analyticB : AnalyticOnNhd ℂ B univ
  typeA : FiniteType A
  typeB : FiniteType B
  hermitianA : ∀ v, A (bar v) = conj (A v)
  hermitianB : ∀ v, B (bar v) = conj (B v)
  unit : A 0 = 1
  left : ∀ v, exponentialTransform K v = A v * B v
  right : ∀ v, exponentialTransform L v = A v * B (-v)

variable {D J : (E →L[ℝ] ℂ) → ℂ}

/-- Complex-linear evaluation at a spatial point. -/
def evalDual (x : E) : V →L[ℂ] ℂ where
  toFun := fun v => v x
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  cont := continuous_id.clm_apply continuous_const

def alpha (K L : Set E) (D : V → ℂ) (v : V) :=
  Complex.exp (v (plus K L)) * D v

def beta (K L : Set E) (J : V → ℂ) (v : V) :=
  (volume.real K : ℂ) * Complex.exp (v (minus K L)) * J v

theorem corrected_analytic (h : Coherent K L D J) :
    AnalyticOnNhd ℂ (alpha K L D) univ ∧ AnalyticOnNhd ℂ (beta K L J) univ :=
  ⟨((evalDual (plus K L)).analyticOnNhd univ).cexp.mul h.analyticD,
    (analyticOnNhd_const.mul ((evalDual (minus K L)).analyticOnNhd univ).cexp).mul h.analyticJ⟩

theorem continuous_transform (hK : Body K) : Continuous (exponentialTransform K) := by
  apply continuous_parametric_integral_of_continuous _ hK.compact
  exact Complex.continuous_exp.comp (continuous_fst.clm_apply continuous_snd)

private theorem on_dense {X : Type} [TopologicalSpace X] {S : Set X} (dense : Dense S)
    {f g : X → ℂ} (cf : Continuous f) (cg : Continuous g) (eq : ∀ v ∈ S, f v = g v)
    (v : X) : f v = g v :=
  closure_minimal (show S ⊆ {x | f x = g x} from fun x hx => eq x hx)
    (isClosed_eq cf cg) (dense v)

theorem Coherent.factorization (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (h : Coherent K L D J) :
    Factorization K L (alpha K L D) (beta K L J) := by
  obtain ⟨S, dense, stable, matchLine⟩ := h.lines
  obtain ⟨R,pos,d,j⟩ := h.estimate
  obtain ⟨a,b⟩ := corrected_analytic h
  have ca : Continuous (alpha K L D) := continuousOn_univ.mp a.continuousOn
  have cb : Continuous (beta K L J) := continuousOn_univ.mp b.continuousOn
  have matchAB (v) (hv : v ∈ S) (t : ℂ) :
      alpha K L D (t • v) = lineA K L v t ∧ beta K L J (t • v) = lineB K L v t := by
    obtain ⟨l,r⟩ := matchLine v hv t
    rw [alpha, beta, l, r]
    exact ⟨rfl,rfl⟩
  have match1 (v) (hv : v ∈ S) :
      alpha K L D v = lineA K L v 1 ∧ beta K L J v = lineB K L v 1 := by
    have e : (1:ℂ) • v = v := by ext x; simp
    have m := matchAB v hv 1
    rw [e] at m
    exact m
  refine ⟨a,b,?_,corrected_type h.analyticJ pos j _ _,?_,?_,?_,?_,?_⟩
  · simpa only [one_mul] using! corrected_type h.analyticD pos d (plus K L) 1
  · apply on_dense dense (ca.comp bar_continuous) (Complex.continuous_conj.comp ca)
    intro v hv
    change alpha K L D (bar v) = conj (alpha K L D v)
    rw [(match1 _ (stable v hv)).1, (match1 v hv).1, (line_conj hK hL v 1).1, map_one]
  · apply on_dense dense (cb.comp bar_continuous) (Complex.continuous_conj.comp cb)
    intro v hv
    change beta K L J (bar v) = conj (beta K L J v)
    rw [(match1 _ (stable v hv)).2, (match1 v hv).2, (line_conj hK hL v 1).2, map_one]
  · obtain ⟨v,hv⟩ := dense.nonempty
    have z : (0:ℂ) • v = 0 := by ext x; simp
    rw [← z, (matchAB v hv 0).1, (line_zero K L v).1]
  · apply on_dense dense (continuous_transform hK) (ca.mul cb)
    intro v hv
    have u : (1:ℂ) • v = v := by ext x; simp
    have p := (line_factorization hK hL eq v 1).1
    rw [u] at p
    rw [Pi.mul_apply, (match1 v hv).1, (match1 v hv).2, p]
  · apply on_dense dense (continuous_transform hL) (ca.mul (cb.comp continuous_neg))
    intro v hv
    have u : (1:ℂ) • v = v := by ext x; simp
    have neg : (-1:ℂ) • v = -v := by ext x; simp
    have p := (line_factorization hK hL eq v 1).2
    rw [u] at p
    change exponentialTransform L v = alpha K L D v * beta K L J (-v)
    rw [(match1 v hv).1, ← neg, (matchAB v hv (-1)).2, p]

end Matheron.Liu
