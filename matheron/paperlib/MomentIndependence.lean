import MomentParseval
import MomentBalance

open Set Filter MeasureTheory Matheron.Moments
open scoped Topology
noncomputable section
namespace Matheron.Fibre.Modes.Profile

variable (P : Profile)

def normal (f : Test) (n : ℕ) := P.moment n f / P.moment 0 f

def defect (n : ℕ) (f : Test) :=
  P.moment n f * P.moment 0 (-f) - P.moment n (-f) * P.moment 0 f

def EvenMoments := ∀ n f, P.defect n f = 0

def regular (i : ℕ) : Set Test :=
  {f | P.moment 0 f ≠ 0 ∧ P.moment 0 (-f) ≠ 0 ∧ P.defect i f ≠ 0}

theorem reflected_entire (n : ℕ) :
    AnalyticOnNhd ℂ (fun f => P.moment n (-f)) univ :=
  (P.entire_moment n).comp analyticOnNhd_id.neg (mapsTo_univ _ _)

theorem regular_open (i : ℕ) : IsOpen (P.regular i) := by
  have a (n : ℕ) : Continuous (P.moment n) :=
    continuous_iff_continuousAt.mpr fun f => ((P.entire_moment n) f trivial).continuousAt
  have b (n : ℕ) : Continuous (fun f => P.moment n (-f)) := (a n).comp continuous_neg
  exact (isOpen_ne_fun (a 0) continuous_const).inter
    ((isOpen_ne_fun (b 0) continuous_const).inter
      (isOpen_ne_fun (((a i).mul (b 0)).sub ((b i).mul (a 0))) continuous_const))

theorem regular_nonempty (v : Varies P.D P.r) {i : ℕ} (u : ∃ f, P.defect i f ≠ 0) :
    (P.regular i).Nonempty := by
  by_contra h
  have a : AnalyticOnNhd ℂ (P.defect i) univ :=
    ((P.entire_moment i).mul (P.reflected_entire 0)).sub
      ((P.reflected_entire i).mul (P.entire_moment 0))
  have z : P.defect i =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [((P.entire_moment 0) 0 trivial).continuousAt.eventually_ne (P.mass_ne v),
      ((P.reflected_entire 0) 0 trivial).continuousAt.eventually_ne (by
        simpa using P.mass_ne v)] with f l r
    by_contra n
    exact h ⟨f,l,r,n⟩
  obtain ⟨f,hf⟩ := u
  exact hf (congrFun (a.eq_of_eventuallyEq analyticOnNhd_const z) f)

def flip (i : ℕ) (t : P.regular i) : P.regular i := by
  refine ⟨-t.val,t.property.2.1,by simpa using t.property.1,?_⟩
  have e : P.defect i (-t.val) = -P.defect i t.val := by simp [defect]
  rw [e]
  exact neg_ne_zero.mpr t.property.2.2

private theorem spectral_relation {c p q h : ℂ}
    (law : ∀ f, c * (P.moment 2 f * P.moment 0 (-f)) =
      p * (P.moment 1 f * P.moment 1 (-f)) + q * (P.moment 1 f * P.moment 0 (-f)) +
        h * (P.moment 0 f * P.moment 0 (-f))) :
    c * P.moment 2 0 = p * P.moment 2 0 + q * P.moment 1 0 + h * P.moment 0 0 := by
  have r : (fun ξ => c * P.spectrum 2 0 ξ) =
      fun ξ => p * P.spectrum 1 1 ξ + q * P.spectrum 1 0 ξ + h * P.spectrum 0 0 ξ :=
    funext fun ξ => law (imaginary ξ)
  have i := (P.parseval 1 1).1.const_mul p
  have j := (P.parseval 1 0).1.const_mul q
  have l := (P.parseval 0 0).1.const_mul h
  have e := congrArg (fun g : EuclideanBase → ℂ => ∫ ξ, g ξ) r
  have ij : Integrable (fun ξ => p * P.spectrum 1 1 ξ + q * P.spectrum 1 0 ξ) := i.add j
  rw [integral_add ij l,integral_add i j,integral_const_mul,integral_const_mul,
      integral_const_mul,integral_const_mul,(P.parseval 2 0).2,(P.parseval 1 1).2,
      (P.parseval 1 0).2,(P.parseval 0 0).2] at e
  exact e

theorem rigid_moments (v : Varies P.D P.r) {i : ℕ} (u : (P.regular i).Nonempty) :
    Rigid (P.flip i) (fun t => P.normal t.val 1) (fun t => P.normal t.val 2) := by
  intro c p q h rel
  obtain ⟨z,hz⟩ := u
  have a := P.entire_moment
  have b := P.reflected_entire
  have law (f : Test) : c * (P.moment 2 f * P.moment 0 (-f)) =
      p * (P.moment 1 f * P.moment 1 (-f)) + q * (P.moment 1 f * P.moment 0 (-f)) +
      h * (P.moment 0 f * P.moment 0 (-f)) := by
    refine congrFun (AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := z)
      (analyticOnNhd_const.mul ((a 2).mul (b 0)))
      (((analyticOnNhd_const.mul ((a 1).mul (b 1))).add
        (analyticOnNhd_const.mul ((a 1).mul (b 0)))).add
        (analyticOnNhd_const.mul ((a 0).mul (b 0)))) ?_) f
    filter_upwards [(P.regular_open i).eventually_mem hz] with t ht
    simp only [Pi.add_apply]
    have e := rel ⟨t,ht⟩
    have m := ht.1
    have n := ht.2.1
    dsimp only [normal,flip] at e
    field_simp at e
    linear_combination e
  have w := P.spectral_relation law
  have l := law 0
  rw [neg_zero] at l
  have hp : p = 0 := by
    apply (mul_eq_zero.mp (show p * (P.moment 2 0 * P.moment 0 0 -
      P.moment 1 0 * P.moment 1 0) = 0 by
        linear_combination l - P.moment 0 0 * w)).resolve_right
    exact sub_ne_zero.mpr (P.variance v)
  have lin (f : Test) : c * P.moment 2 f + (-q) * P.moment 1 f + (-h) * P.moment 0 f = 0 := by
    refine congrFun (AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := z)
      (((analyticOnNhd_const.mul (a 2)).add (analyticOnNhd_const.mul (a 1))).add
      (analyticOnNhd_const.mul (a 0))) analyticOnNhd_const ?_) f
    filter_upwards [(P.regular_open i).eventually_mem hz] with t ht
    simp only [Pi.add_apply]
    apply mul_right_cancel₀ ht.2.1
    have r := law t
    rw [hp,zero_mul] at r
    linear_combination r
  obtain ⟨hc,hq,hh⟩ := P.injective_powers v lin
  exact ⟨hc,hp,neg_eq_zero.mp hq,neg_eq_zero.mp hh⟩

end Matheron.Fibre.Modes.Profile
