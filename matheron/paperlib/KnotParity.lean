import KnotHull

/-! A zero at an integer multiple of π forces the same parity at
every extreme point. In particular zero is a possible projected knot
only at even levels. This includes vertical faces. -/
open Set MeasureTheory Real Matheron.Corner
noncomputable section
namespace Matheron.FourRays.Panel
variable {D : Set (ℝ × ℝ)} (h : Panel D)

private theorem flat_centre {ρ : Measure ℝ} {c : ℝ} {S : Set ℝ}
    (supp : ∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1)
    (rep : ∀ x ∈ Ico (0:ℝ) 1, width D x = c + ∫ a, 1-max x a ∂ρ)
    (cl : IsClosed S) (car : ∀ᵐ a ∂ρ, a ∈ S) (out : 0 ∉ S)
    (even : ∀ x, width D (-x) = width D x) : FlatAt D 0 := by
  obtain ⟨δ,p,miss⟩ := Metric.mem_nhds_iff.mp (cl.isOpen_compl.mem_nhds out)
  let t := min (δ/2) (1/2)
  have pos : 0 < t := by unfold t; positivity
  have lt : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have small : t < δ := (min_le_left _ _).trans_lt (half_lt_self p)
  have eq : width D 0 = width D t := by
    rw [rep 0 (by norm_num),rep t ⟨pos.le,lt⟩]
    congr 1
    apply integral_congr_ae
    filter_upwards [supp,car] with a ha mem
    have le : t ≤ a := by
      by_contra! low
      exact miss (show a ∈ Metric.ball 0 δ by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ha.1]
        exact low.trans small) mem
    rw [max_eq_right ha.1,max_eq_right le]
  refine ⟨-t,⟨by linarith,by linarith⟩,t,⟨by linarith,lt.le⟩,
    neg_lt_zero.mpr pos,by ring,?_⟩
  rw [even,eq,two_mul]

include h

private theorem extreme_knot {ρ : Measure ℝ} {c : ℝ}
    (hi : Integrable (fun a : ℝ => 1-a) ρ) (supp : ∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1)
    (rep : ∀ x ∈ Ico (0:ℝ) 1, width D x = c + ∫ a, 1-max x a ∂ρ)
    {A : Set ℝ} (cl : IsClosed A) (car : ∀ᵐ a ∂ρ, a ∈ A) (one : 1 ∈ A)
    {p : ℝ × ℝ} (hp : p ∈ D.extremePoints ℝ) : |p.1| ∈ A := by
  obtain ⟨s,z⟩ := p
  change |s| ∈ A
  by_contra out
  have hs : s ∈ Icc (-1:ℝ) 1 := by rw [← h.proj]; exact ⟨_,hp.1,rfl⟩
  have lt : |s| < 1 := lt_of_le_of_ne (abs_le.mpr hs) (fun e => out (e.symm ▸ one))
  apply h.not_flat hp
  rcases lt_trichotomy s 0 with neg|rfl|pos
  · rw [abs_of_neg neg] at out lt
    exact h.reflect_flat (between_knots hi supp rep cl car ⟨neg_pos.mpr neg,lt⟩ out)
  · rw [abs_zero] at out
    exact flat_centre supp rep cl car out h.even
  rw [abs_of_pos pos] at out lt
  exact between_knots hi supp rep cl car ⟨pos,lt⟩ out

/-- The nonpositive sign and the equality case at the grid are used
separately. Away from equality one can interpolate in each open band. -/
theorem grid_weight (j : ℕ) (hj : 0 < j) :
    (-1:ℝ)^j * profileRay (width D) (j*π) ≤ 0 ∧
    (profileRay (width D) (j*π) = 0 →
      ∀ p ∈ D.extremePoints ℝ, chordWeight j |p.1| = 0) := by
  obtain ⟨c,ρ,_,sf,hi,supp,rep⟩ := decreasing_profile
    (h.concave.subset (Icc_subset_Icc (by norm_num) le_rfl) (convex_Icc _ _))
    h.decreasing (fun _ _ => measureReal_nonneg)
  have nn : 0 ≤ chordWeight j := fun _ => sub_nonneg.mpr (cos_le_one _)
  have int : Integrable (chordWeight j) ρ := chord_integrable hi (j*π)
  have eq := chord_grid (chord_transform c hi supp) j hj
  rw [profile_as_chord rep]
  refine ⟨?_,fun zero p hp => ?_⟩
  · apply nonpos_of_mul_nonpos_right _ (pow_pos (mul_pos (Nat.cast_pos.mpr hj) pi_pos) 2)
    rw [eq]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (integral_nonneg nn)
  change (chordRay ρ c (j*π)).re = 0 at zero
  rw [zero,mul_zero,mul_zero] at eq
  have car := (integral_eq_zero_iff_of_nonneg nn int).mp
    ((mul_eq_zero.mp eq.symm).resolve_left (by norm_num))
  exact h.extreme_knot hi supp rep (A := {a | chordWeight j a = 0})
    (isClosed_eq (by unfold chordWeight; fun_prop) continuous_const) car
    (by simp [chordWeight]) hp

theorem extreme_phase (j : ℕ) (hj : 0 < j) (zero : profileRay (width D) (j*π) = 0)
    {p : ℝ × ℝ} (hp : p ∈ D.extremePoints ℝ) :
    ∃ k : ℤ, (j:ℝ)*p.1 = (j:ℝ) + 2*k := by
  have hz := (h.grid_weight j hj).2 zero p hp
  unfold chordWeight at hz
  obtain ⟨l,e⟩ := (Real.cos_eq_one_iff _).mp (sub_eq_zero.mp hz).symm
  have eq : (j:ℝ)*|p.1| = (j:ℝ) - 2*l := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    linear_combination e
  rcases le_total 0 p.1 with hs|hs
  · rw [abs_of_nonneg hs] at eq
    exact ⟨-l,by push_cast; linarith⟩
  rw [abs_of_nonpos hs] at eq
  exact ⟨l-j,by push_cast; linarith⟩

end Matheron.FourRays.Panel
