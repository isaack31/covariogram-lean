import Rays

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
namespace Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
local notation "V" => E →L[ℝ] ℂ

/-! Coordinate-free lines in the complexified dual. On real directions
the Laplace parameter is real and the Fourier parameter is imaginary. -/

def plus (K L : Set E) := (2 : ℝ)⁻¹ • (centre K + centre L)
def minus (K L : Set E) := (2 : ℝ)⁻¹ • (centre K - centre L)

def first (K L : Set E) (v : V) := canonical (common (ray K v) (ray L v))
def second (K L : Set E) (v : V) := canonical (rest (ray K v) (ray L v))

def lineA (K L : Set E) (v : V) (t : ℂ) :=
  Complex.exp (t * v (plus K L)) * first K L v t

def lineB (K L : Set E) (v : V) (t : ℂ) :=
  (volume.real K : ℂ) * Complex.exp (t * v (minus K L)) * second K L v t

theorem line_entire (hK : Body K) (L : Set E) (v : V) :
    Differentiable ℂ (lineA K L v) ∧ Differentiable ℂ (lineB K L v) := by
  have a : Differentiable ℂ (first K L v) := ((ray_valid hK v).common_sum _).entire
  have b : Differentiable ℂ (second K L v) := ((ray_valid hK v).rest_sum _).entire
  exact ⟨(((differentiable_id.mul_const _).cexp).mul a),
    (((differentiable_id.mul_const _).cexp.const_mul _).mul b)⟩

theorem line_zero (K L : Set E) (v : V) : lineA K L v 0 = 1 ∧ lineB K L v 0 = volume.real K := by
  simp [lineA, lineB, first, second, canonical_zero]

theorem products_conj (hK : Body K) (hL : Body L) (v : V) (s : ℂ) :
    first K L (bar v) s = conj (first K L v (conj s)) ∧
    second K L (bar v) s = conj (second K L v (conj s)) := by
  have m {M : Set E} (h : Body M) : mult (ray M (bar v)) = fun z => mult (ray M v) (conj z) :=
    funext ((ray_valid h v).mult_conj (ray_valid h _) (ray_conj M v))
  constructor
  · rw [first, first, ← canonical_conj ((ray_valid hK v).common_sum _)]
    unfold common
    rw [m hK, m hL]
  · rw [second, second, ← canonical_conj ((ray_valid hK v).rest_sum _)]
    unfold rest
    rw [m hK, m hL]

theorem line_conj (hK : Body K) (hL : Body L) (v : V) (s : ℂ) :
    lineA K L (bar v) s = conj (lineA K L v (conj s)) ∧
    lineB K L (bar v) s = conj (lineB K L v (conj s)) := by
  obtain ⟨a,b⟩ := products_conj hK hL v s
  have barx (x : E) : bar v x = conj (v x) := rfl
  unfold lineA lineB
  rw [a,b]
  simp only [barx, map_mul, ← Complex.exp_conj, Complex.conj_conj, Complex.conj_ofReal]
  exact ⟨trivial,trivial⟩

private theorem centres (K L : Set E) :
    plus K L + minus K L = centre K ∧ plus K L - minus K L = centre L := by
  unfold plus minus
  rw [← smul_add, ← smul_sub,
    show centre K + centre L + (centre K - centre L) = (2:ℝ) • centre K by rw [two_smul]; abel,
    show centre K + centre L - (centre K - centre L) = (2:ℝ) • centre L by rw [two_smul]; abel,
    inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0), inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact ⟨rfl,rfl⟩

/-- On every complex line the two canonical products, corrected by
the actual centroids, give the two identities of Liu et al. (3.1).
This theorem does not assert holomorphic dependence on v. -/
theorem line_factorization (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (v : V) (s : ℂ) :
    exponentialTransform K (s • v) = lineA K L v s * lineB K L v s ∧
    exponentialTransform L (s • v) = lineA K L v s * lineB K L v (-s) := by
  obtain ⟨one,two⟩ := (ray_valid hK v).products (ray_valid hL v) (ray_identity hK hL eq v) s
  rw [ray_deriv hK] at one
  rw [ray_deriv hL] at two
  have recov {M : Set E} (h : Body M) (vol : volume.real M = volume.real K) :
      exponentialTransform M (s • v) = (volume.real K : ℂ) * ray M v s := by
    rw [ray, ← vol, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (vol_pos h).ne')]
  obtain ⟨sum,diff⟩ := centres K L
  have p := congrArg v sum
  have q := congrArg v diff
  rw [map_add] at p
  rw [map_sub] at q
  constructor
  · rw [recov hK rfl, one, ← p, add_mul, Complex.exp_add]
    unfold lineA lineB first second
    rw [mul_comm s (v (minus K L)), mul_comm s (v (plus K L))]
    ring
  · rw [recov hL (same_volume eq).symm, two, ← q, sub_mul, sub_eq_add_neg, Complex.exp_add]
    unfold lineA lineB first second
    rw [neg_mul, mul_comm s (v (minus K L)), mul_comm s (v (plus K L))]
    ring

end Matheron.Liu
