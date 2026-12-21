import DiskPersistence
import LiftLog
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Pi.Bounds

/-! Two exponential limits along a path. A common holomorphic factor
has a zero at the origin for arbitrarily large indices. A moving circle in the first limit
and a single closed disk at the target rule out a nonzero determinant. -/
open Set Filter Metric
open scoped Topology unitInterval
noncomputable section
namespace Matheron.Contact


variable {A B C D : I → ℂ}

def rows (A B C D : I → ℂ) (p : I × ℂ) : ℂ × ℂ :=
  (A p.1 - B p.1 * Complex.exp p.2, C p.1 - D p.1 * Complex.exp p.2)

/-- Only simultaneous zeros of the limits can be approached by zeros
of the factor on compact sets. No multiplicity information is needed. -/
def CommonRows (A B C D : I → ℂ) : Prop :=
  ∃ g : ℕ → I → ℂ → ℂ, (∀ j, Continuous (Function.uncurry (g j))) ∧
    (∀ j t, Differentiable ℂ (g j t)) ∧ (∃ᶠ j in atTop, g j 0 0 = 0) ∧
    ∀ K, IsCompact K → (∀ p ∈ K, rows A B C D p ≠ 0) →
      ∀ᶠ j in atTop, ∀ p ∈ K, g j p.1 p.2 ≠ 0

theorem CommonRows.of_limits {g : ℕ → I → ℂ → ℂ} {F : ℕ → I × ℂ → ℂ × ℂ}
    (ct : ∀ j, Continuous (Function.uncurry (g j)))
    (hol : ∀ j t, Differentiable ℂ (g j t)) (seed : ∃ᶠ j in atTop, g j 0 0 = 0)
    (divides : ∀ j p, g j p.1 p.2 = 0 → F j p = 0)
    (cont : Continuous (rows A B C D))
    (lim : ∀ K, IsCompact K → TendstoUniformlyOn F (rows A B C D) atTop K) :
    CommonRows A B C D := by
  refine ⟨g,ct,hol,seed,fun K hK free => ?_⟩
  rcases K.eq_empty_or_nonempty with e | ne
  · simp [e]
  obtain ⟨q,hq,m⟩ := hK.exists_isMinOn ne cont.norm.continuousOn
  have pos := norm_pos_iff.mpr (free q hq)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (lim K hK) _ pos] with j hj
  intro p hp z
  have bad := hj p hp
  rw [divides j p z,dist_zero_right] at bad
  exact bad.not_ge (m hp)

/-- Restrict or reparametrize a path without moving its initial zero. -/
theorem CommonRows.reparam (h : CommonRows A B C D) {γ : I → I}
    (ct : Continuous γ) (start : γ 0 = 0) :
    CommonRows (A ∘ γ) (B ∘ γ) (C ∘ γ) (D ∘ γ) := by
  obtain ⟨g,cg,an,seed,avoid⟩ := h
  let f (p : I × ℂ) := (γ p.1,p.2)
  have cf : Continuous f := (ct.comp continuous_fst).prodMk continuous_snd
  refine ⟨fun j t => g j (γ t),fun j => (cg j).comp cf,fun j t => an j (γ t),
    seed.mono fun _ eq => by simpa [start] using eq,fun K hK free => ?_⟩
  have h := avoid _ (hK.image cf) (by
    rintro _ ⟨p,hp,rfl⟩
    exact free p hp)
  exact h.mono fun _ e p hp => e _ ⟨p,hp,rfl⟩

theorem CommonRows.seed (h : CommonRows A B C D) : A 0 = B 0 ∧ C 0 = D 0 := by
  obtain ⟨g,_,_,start,avoid⟩ := h
  have e : rows A B C D (0,0) = 0 := by
    by_contra hn
    obtain ⟨j,sj,hj⟩ := (start.and_eventually
      (avoid {(0,0)} isCompact_singleton (by simpa using hn))).exists
    exact hj (0,0) rfl sj
  simpa [rows, Prod.ext_iff, sub_eq_zero] using e

private theorem unit_circle {z : ℂ} (hz : z ∈ sphere (0:ℂ) 1) : Complex.exp z ≠ 1 := by
  rw [mem_sphere,dist_zero_right] at hz
  have b := Complex.abs_im_le_norm z
  rw [hz,abs_le] at b
  intro e
  have le := Complex.log_exp (x := z) (by linarith [Real.pi_gt_three])
    (by linarith [Real.pi_gt_three])
  rw [e,Complex.log_one] at le
  simp [← le] at hz

theorem CommonRows.det (h : CommonRows A B C D) (ca : Continuous A) (cb : Continuous B)
    (na : ∀ t, A t ≠ 0) (nb : ∀ t, B t ≠ 0) (t : I) :
    A t * D t = B t * C t := by
  obtain ⟨L,cl,zero,ex⟩ := path_log (γ := fun s => A s / B s) (ca.div cb nb) (fun s => div_ne_zero (na s) (nb s))
    (by rw [h.seed.1,div_self (nb 0)])
  obtain ⟨g,ct,hol,start,avoid⟩ := h
  let shift (p : I × ℂ) := (p.1,L p.1+p.2)
  have cs : Continuous shift := continuous_fst.prodMk ((cl.comp continuous_fst).add continuous_snd)
  have free := avoid _ (((isCompact_univ (X := I)).prod
      (isCompact_sphere (0:ℂ) 1)).image cs) (by
    rintro _ ⟨⟨s,z⟩,⟨_,hz⟩,rfl⟩ eq
    have e : A s - B s * Complex.exp (L s+z) = 0 := congrArg Prod.fst eq
    rw [Complex.exp_add,ex,← mul_assoc,mul_div_cancel₀ _ (nb s)] at e
    exact unit_circle hz (mul_left_cancel₀ (na s) ((sub_eq_zero.mp e).symm.trans
      (mul_one _).symm)))
  by_contra ne
  have stop := avoid _ ((isCompact_singleton (x := t)).prod (isCompact_closedBall (L t) 1))
    (by
      rintro ⟨s,z⟩ ⟨(rfl : s = t),_⟩ eq
      have e : A s - B s * Complex.exp z = 0 := congrArg Prod.fst eq
      have f : C s - D s * Complex.exp z = 0 := congrArg Prod.snd eq
      apply ne
      linear_combination D s * e - B s * f)
  obtain ⟨j,sj,hj,kj⟩ := (start.and_eventually (free.and stop)).exists
  obtain ⟨z,hz,root⟩ := disk_persistence (g := fun s z => g j s (L s+z))
    ((ct j).comp cs) (fun s => (hol j s).comp (differentiable_const _ |>.add differentiable_id))
    (fun s z hz => hj _ ⟨(s,z),⟨mem_univ _,hz⟩,rfl⟩) (a := 0)
    (by simpa [zero] using sj) t
  exact kj (t,L t+z) ⟨rfl,by simpa [mem_closedBall] using hz⟩ root

end Matheron.Contact
