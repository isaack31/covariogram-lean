import RootPersistence
import Mathlib.Analysis.Normed.Module.Connected

/-! A crossing in two complex coordinates. If the two factors each
carry one root, conjugation on the real diameter and separation on
the circle force a common real zero. No choice of a square root of
the discriminant is needed. -/
open Set Filter Metric Matheron.Liu
open scoped Topology ComplexConjugate
noncomputable section
namespace Matheron.DoubleTilt.Turn

private theorem same_sign {T : Type} [TopologicalSpace T] {S : Set T}
    (c : IsPreconnected S) {f : T → ℝ} (hf : ContinuousOn f S)
    (nz : ∀ t ∈ S, f t ≠ 0) {x y : T} (hx : x ∈ S) (hy : y ∈ S) :
    0 < f x * f y := by
  have no {u v : T} (hu : u ∈ S) (hv : v ∈ S) (l : f u < 0) (r : 0 < f v) : False := by
    obtain ⟨z,hz,e⟩ := c.intermediate_value hu hv hf
      (show (0:ℝ) ∈ Icc (f u) (f v) from ⟨l.le,r.le⟩)
    exact nz z hz e
  rcases (nz x hx).lt_or_gt with a|a <;> rcases (nz y hy).lt_or_gt with b|b
  · exact mul_pos_of_neg_of_neg a b
  · exact (no hx hy a b).elim
  · exact (no hy hx b a).elim
  exact mul_pos a b

private theorem side {r : ℝ} (hr : 0 < r) {v u : ℂ} (hv : ‖v‖ = r)
    (close : ‖u-v‖ < r) : 0 < (u * conj v).re := by
  have bound := (Complex.abs_re_le_norm ((u-v) * conj v)).trans_lt (by
    rw [norm_mul,RCLike.norm_conj,hv]
    exact mul_lt_mul_of_pos_right close hr : ‖(u-v) * conj v‖ < r*r)
  rw [sub_mul,Complex.sub_re,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
    hv,sq] at bound
  linarith [(abs_lt.mp bound).1]

def Opposite (r : ℝ) (v x y : ℂ) : Prop :=
  (‖x-v‖ < r ∧ ‖y-(-v)‖ < r) ∨ (‖y-v‖ < r ∧ ‖x-(-v)‖ < r)

def Stable (x y : ℂ) : Prop := (conj x = x ∨ conj x = y) ∧ (conj y = y ∨ conj y = x)

private theorem pure {x y : ℂ} (s : Stable x y) :
    (x-y).re = 0 ∨ (x-y).im = 0 := by
  rcases s with ⟨hx|hx,hy|hy⟩
  · have a := congrArg Complex.im hx
    have b := congrArg Complex.im hy
    simp only [Complex.conj_im] at a b
    exact .inr (by rw [Complex.sub_im]; linarith)
  · exact .inl (by rw [Complex.sub_re,← hy,Complex.conj_re,sub_self])
  · exact .inl (by rw [Complex.sub_re,← hx,Complex.conj_re,sub_self])
  exact .inl (by rw [Complex.sub_re,← hx,Complex.conj_re,sub_self])

theorem collision {r : ℝ} (hr : 0 < r) {a b : ℂ → ℂ}
    (ca : ContinuousOn a (closedBall 0 r)) (cb : ContinuousOn b (closedBall 0 r))
    (rim : ∀ v ∈ sphere (0:ℂ) r, Opposite r v (a v) (b v))
    (real : ∀ t ∈ Icc (-r) r, Stable (a t) (b t)) :
    ∃ t ∈ Icc (-r) r, a t = b t ∧ (a t).im = 0 := by
  let f (z : ℂ) := ((a z - b z) * conj z).re
  let g (t : ℝ) := (a t - b t).re - (a t - b t).im
  have cf : ContinuousOn f (sphere (0:ℂ) r) :=
    (Complex.continuous_re.comp_continuousOn
      ((ca.sub cb).mul Complex.continuous_conj.continuousOn)).mono sphere_subset_closedBall
  have sub : MapsTo (fun t : ℝ => (t:ℂ)) (Icc (-r) r) (closedBall 0 r) := by
    intro t ht
    simpa [mem_closedBall,Real.norm_eq_abs] using abs_le.mpr ht
  have ct := (ca.sub cb).comp Complex.continuous_ofReal.continuousOn sub
  have cg : ContinuousOn g (Icc (-r) r) :=
    (Complex.continuous_re.comp_continuousOn ct).sub (Complex.continuous_im.comp_continuousOn ct)
  have nz (v : ℂ) (hv : v ∈ sphere (0:ℂ) r) : f v ≠ 0 := by
    have h := mem_sphere_zero_iff_norm.mp hv
    have opposite {u : ℂ} (close : ‖u-(-v)‖ < r) : (u * conj v).re < 0 := by
      simpa only [map_neg,mul_neg,Complex.neg_re,neg_pos] using side hr (show ‖-v‖ = r by rw [norm_neg,h]) close
    unfold f
    rw [sub_mul,Complex.sub_re,sub_ne_zero]
    rcases rim v hv with ⟨p,q⟩|⟨p,q⟩
    · exact ((opposite q).trans (side hr h p)).ne'
    exact ((opposite q).trans (side hr h p)).ne
  have dim := Module.one_lt_rank_of_one_lt_finrank
    (show 1 < Module.finrank ℝ ℂ by rw [Complex.finrank_real_complex]; decide)
  have l : (-r:ℝ) ∈ Icc (-r) r := left_mem_Icc.mpr (by linarith)
  have h : r ∈ Icc (-r) r := right_mem_Icc.mpr (by linarith)
  have x : ((-r:ℝ):ℂ) ∈ sphere (0:ℂ) r := by simp [abs_of_pos hr]
  have y : (r:ℂ) ∈ sphere (0:ℂ) r := by simp [abs_of_pos hr]
  have edge (t : ℝ) (ht : t ∈ Icc (-r) r) (hv : (t:ℂ) ∈ sphere (0:ℂ) r) :
      f t = g t * t := by
    have e : f t = (a t-b t).re * t := by simp [f,Complex.mul_re]
    rcases pure (real t ht) with re|im
    · exact (nz _ hv (by rw [e,re,zero_mul])).elim
    rw [e]
    simp only [g,im,sub_zero]
  have pos := same_sign (isConnected_sphere dim (0:ℂ) hr.le).2 cf nz x y
  rw [edge _ l x,edge _ h y] at pos
  by_contra no
  have off (t : ℝ) (ht : t ∈ Icc (-r) r) : g t ≠ 0 := by
    intro z
    have s := real t ht
    have e : a t = b t := by
      rw [← sub_eq_zero]
      unfold g at z
      rcases pure s with h|h <;> apply Complex.ext <;>
        simp only [Complex.zero_re,Complex.zero_im] <;> linarith
    have id : conj (a t) = a t := s.1.elim id fun q => q.trans e.symm
    have j := congrArg Complex.im id
    rw [Complex.conj_im] at j
    exact no ⟨t,ht,e,by linarith⟩
  have neg := mul_pos (same_sign isPreconnected_Icc cg off l h) (sq_pos_of_pos hr)
  linarith only [pos,neg]

end Matheron.DoubleTilt.Turn
