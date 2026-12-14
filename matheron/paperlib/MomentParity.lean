import MomentIndependence

open Set Filter MeasureTheory Matheron.Moments Finset
noncomputable section
namespace Matheron.Fibre.Modes.Profile

variable (P Q : Profile) {k : Kernel}

def raw (f : Test) (n : ℕ) := P.moment n f

private theorem mix_normal (k : Kernel) (f g : Test) (n : ℕ) :
    Moments.mix k (P.normal f) (Q.normal g) n =
      Moments.mix k (P.raw f) (Q.raw g) n / (P.moment 0 f * Q.moment 0 g) := by
  rw [Moments.mix,Moments.mix,sum_div]
  refine sum_congr rfl fun t _ => ?_
  simp only [normal,raw,div_eq_mul_inv,mul_inv]
  ring

private theorem conv_normal (k : Kernel) (f g l m : Test) (n : ℕ) :
    Moments.conv (Moments.mix k (P.normal f) (Q.normal g)) (Moments.mix k (P.normal l) (Q.normal m)) n =
    Moments.conv (Moments.mix k (P.raw f) (Q.raw g)) (Moments.mix k (P.raw l) (Q.raw m)) n /
      (P.moment 0 f * Q.moment 0 g * (P.moment 0 l * Q.moment 0 m)) := by
  rw [Moments.conv,Moments.conv,sum_div]
  exact sum_congr rfl fun t _ => by rw [mix_normal,mix_normal,div_mul_div_comm]

theorem normal_balance (f g : Test)
    (h : Balance k (P.raw f) (Q.raw g) (P.raw (-f)) (Q.raw (-g))) :
    Balance k (P.normal f) (Q.normal g) (P.normal (-f)) (Q.normal (-g)) := by
  unfold Balance at h ⊢
  funext n
  rw [conv_normal,conv_normal,h]
  ring_nf

private theorem first (v : Varies P.D P.r) (h : ¬ P.EvenMoments) :
    ∃ i, (P.regular i).Nonempty ∧
      First (P.flip i) (fun t => P.normal t.val) i := by
  classical
  unfold EvenMoments at h
  push Not at h
  let i := Nat.find h
  have ne := P.regular_nonempty v (i := i) (Nat.find_spec h)
  refine ⟨i,ne,fun t => Subtype.ext (neg_neg t.val),
    fun t => div_self t.property.1,?_,?_,P.rigid_moments v ne⟩
  · intro t n hn
    have e : P.defect n t.val = 0 := by
      by_contra l
      exact Nat.find_min h hn ⟨t.val,l⟩
    exact sub_eq_zero.mpr ((div_eq_div_iff t.property.1 t.property.2.1).mpr
      (sub_eq_zero.mp e))
  · intro t e
    exact t.property.2.2 (sub_eq_zero.mpr ((div_eq_div_iff t.property.1 t.property.2.1).mp
      (sub_eq_zero.mp e)))

/-- The coefficient identities for the two Laplace products force reflection
symmetry of every normalized moment on the same side. -/
theorem parity_alternative (v : Varies P.D P.r) (w : Varies Q.D Q.r) (e : Edges k)
    (h : ∀ f g, Balance k (P.raw f) (Q.raw g) (P.raw (-f)) (Q.raw (-g))) :
    P.EvenMoments ∨ Q.EvenMoments := by
  by_contra! n
  obtain ⟨i,hi,x⟩ := P.first v n.1
  obtain ⟨j,hj,y⟩ := Q.first w n.2
  let : Nonempty (P.regular i) := hi.to_subtype
  let : Nonempty (Q.regular j) := hj.to_subtype
  exact no_balance e x y fun t u => P.normal_balance Q _ _ (h t.val u.val)

end Matheron.Fibre.Modes.Profile
