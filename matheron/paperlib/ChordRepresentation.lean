import ChordDerivative
import ChordLayers

/-! A nonnegative increasing concave profile on the open half-line
has a representation by truncated linear functions. -/
open MeasureTheory Set
noncomputable section
namespace Matheron.Contact

theorem represent_profile {L : ℝ → ℝ} (conc : ConcaveOn ℝ (Ioi 0) L)
    (mono : MonotoneOn L (Ioi 0)) (pos : ∀ x > 0, 0 ≤ L x) :
    ∃ P : CurvatureProfile, SFinite P.κ ∧ ∀ t > 0, P.height t = L t := by
  obtain ⟨m,d,pm,anti,pd,inc⟩ := profile_increments conc mono pos
  let b := sInf (d '' Ioi 0)
  have ne : (d '' Ioi 0).Nonempty := ⟨_,1,(zero_lt_one : (0:ℝ) < 1),rfl⟩
  have lower : (0:ℝ) ∈ lowerBounds (d '' Ioi 0) := by
    rintro _ ⟨x,hx,rfl⟩
    exact pd x hx
  have pb : 0 ≤ b := le_csInf ne lower
  let g (x : ℝ) := d x-b
  have ag : AntitoneOn g (Ioi 0) := fun _ hx _ hy le => sub_le_sub (anti hx hy le) le_rfl
  have nn (x : ℝ) (px : 0 < x) : 0 ≤ g x :=
    sub_nonneg.mpr (csInf_le ⟨_,lower⟩ ⟨x,px,rfl⟩)
  have small (q : ℝ) (pq : 0 < q) : ∃ x > 0, g x < q := by
    obtain ⟨_,⟨x,px,rfl⟩,lt⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right b pq)
    exact ⟨x,px,by unfold g; linarith⟩
  have ic (t : ℝ) : IntegrableOn (fun _ : ℝ => b) (Ioc 0 t) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; finiteness)
  have int (t : ℝ) (pt : 0 < t) : IntegrableOn g (Ioc 0 t) :=
    (inc t pt).1.sub (ic t)
  obtain ⟨κ,sf,hk,mom,repr⟩ := hinge_measure ag nn small int
  refine ⟨⟨m,b,κ,pm,pb,hk,mom⟩,sf,fun t pt => ?_⟩
  change m+b*t+(∫ s : ℝ, min t s ∂κ) = L t
  rw [repr t pt]
  unfold g
  rw [integral_sub (inc t pt).1 (ic t),(inc t pt).2,setIntegral_const,smul_eq_mul,
    measureReal_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal pt.le]
  ring

end Matheron.Contact
