import TransportCharts

open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Transport

namespace Charts

private abbrev e : V := (1,0)
private abbrev f : V := (0,1)

private def jac (B : V →L[ℝ] Form) : ℝ := B e e * B f f - B e f * B f e

private theorem jac_pos {B : V →L[ℝ] Form} (h : ∀ v, v ≠ 0 → B v v < 0) : 0 < jac B := by
  have neg := h e (by simp [e])
  let v := B e f • e - B e e • f
  have nv : v ≠ 0 := by
    intro eq
    have := congrArg Prod.snd eq
    simp [v, e, f] at this
    exact neg.ne this
  have a : B e e * jac B = B v v := by
    simp only [v, jac, map_sub, map_smul, sub_apply,
      smul_apply, smul_eq_mul]
    ring
  exact pos_of_mul_neg_right (a.trans_lt (h v nv)) neg.le

private theorem jac_change {A B : V →L[ℝ] Form} {M : V →L[ℝ] V}
    (h : ∀ v, B (M v) = -A v) : M.det * jac B = jac A := by
  have c (v : V) : B v = v.1 • B e + v.2 • B f := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp [e,f]
  have z (v w : V) : area v w * jac B = B v e * B w f - B v f * B w e := by
    rw [c v, c w]
    simp only [jac, area, add_apply, smul_apply,
      smul_eq_mul]
    ring
  have t := z (M e) (M f)
  rw [h,h,area_map,show area e f = 1 by norm_num [area,e,f],mul_one] at t
  simpa only [neg_apply,neg_mul_neg,jac] using t

variable {D : Set V} {r : V → ℝ} {U : Type} [TopologicalSpace U]
    {p : U → V → Form} {T : U → V → V}
variable [InvolutiveNeg U] (P : Charts D p)

private theorem jac_eq (u : U) {x y : V} (hy : y ∈ D) :
    (P.linear u x y : V →L[ℝ] V).det =
      jac (P.A u x) / jac (P.A (-u) y) := by
  apply (eq_div_iff (jac_pos (P.neg (-u) y hy)).ne').mpr
  apply jac_change
  intro v
  simp [linear]

theorem orientation (u : U) {x y : V} (hx : x ∈ D) (hy : y ∈ D) :
    0 < (P.linear u x y : V →L[ℝ] V).det := by
  rw [P.jac_eq u hy]
  exact div_pos (jac_pos (P.neg u x hx)) (jac_pos (P.neg (-u) y hy))

theorem continuous_jac (u : U) {S : V → V} (m : MapsTo S D D) (c : ContinuousOn S D) :
    ContinuousOn (fun x => (P.linear u x (S x) : V →L[ℝ] V).det) D := by
  have j (w : U) : ContinuousOn (fun x => jac (P.A w x)) D := by
    have a := P.cont w
    unfold jac
    fun_prop
  refine ((j u).div ((j (-u)).comp c m)
    (fun x hx => (jac_pos (P.neg (-u) _ (m hx))).ne')).congr ?_
  exact fun _ hx => P.jac_eq _ (m hx)

end Charts
end Matheron.Transport
