import RadialBands
import ImplicitRadius
import SpectralBranches

/-! Passing from normalized chord transforms to the analytic branches
of a joint transform. No smoothness of the support function is needed. -/
open Set Real Matheron.Corner Matheron.FourRays
noncomputable section
namespace Matheron.Spectrum

/-- A root in a prescribed open band, with the data needed for the implicit function. -/
def BandRoot (Z : ℝ → ℂ) (h : ℝ) (n : ℕ) (r : ℝ) : Prop :=
  r*h ∈ Ioo ((n:ℝ)+1) ((n:ℝ)+2) ∧ (Z r).re = 0 ∧
  deriv (fun v => (Z v).re) r ≠ 0 ∧
  ∀ v, v*h ∈ Ioo ((n:ℝ)+1) ((n:ℝ)+2) → (Z v).re = 0 → v = r

/-- The area Jacobian is a single positive scalar on each ray. -/
def ChordLaw (Z : ℝ → ℂ) (h : ℝ) : Prop :=
  0 < h ∧ ∃ (c : ℝ) (F : ℝ → ℝ), 0 < c ∧ Interlaces F ∧
    ∀ t, Z t = ↑(c * F (t*(h*π)))

variable {Z : ℝ → ℂ} {h : ℝ}

theorem ChordLaw.root (ch : ChordLaw Z h) (n : ℕ) : ∃ r, BandRoot Z h n r := by
  obtain ⟨p,c,F,pc,law,eq⟩ := ch
  obtain ⟨z,hz,e,d,unique⟩ := law.2.2 (n+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] at hz unique
  have pos := mul_pos p pi_pos
  let r := z/(h*π)
  have val : r*(h*π) = z := div_mul_cancel₀ _ pos.ne'
  have band (v : ℝ) : v*h ∈ Ioo ((n:ℝ)+1) ((n:ℝ)+2) ↔
      v*(h*π) ∈ Ioo (((n:ℝ)+1)*π) (((n:ℝ)+2)*π) := by
    rw [← mul_assoc,mem_Ioo,mem_Ioo,mul_lt_mul_iff_left₀ pi_pos,mul_lt_mul_iff_left₀ pi_pos]
  refine ⟨r,(band r).mpr (val.symm ▸ hz),?_,?_,?_⟩
  · rw [eq,Complex.ofReal_re,val,e,mul_zero]
  · have g := (differentiableAt_of_deriv_ne_zero d).hasDerivAt.comp_of_eq r
      (hasDerivAt_mul_const (h*π)) val.symm
    have same : (fun v => (Z v).re) = fun v => c * F (v*(h*π)) := by
      funext v
      rw [eq,Complex.ofReal_re]
    rw [same]
    have de := (g.const_mul c).deriv
    simp only [Function.comp_def] at de
    rw [de]
    exact mul_ne_zero pc.ne' (mul_ne_zero d pos.ne')
  · intro v hv zero
    rw [eq,Complex.ofReal_re] at zero
    exact (eq_div_iff pos.ne').mpr
      (unique _ ((band v).mp hv) ((mul_eq_zero.mp zero).resolve_left pc.ne'))

theorem ChordLaw.exhaust (ch : ChordLaw Z h) {r : ℕ → ℝ}
    (br : ∀ n, BandRoot Z h n (r n)) {t : ℝ} (pt : 0 < t) :
    Z t = 0 ↔ ∃ n, t = r n := by
  obtain ⟨p,c,F,pc,law,eq⟩ := ch
  constructor
  · intro zero
    rw [eq,Complex.ofReal_eq_zero] at zero
    have fz := (mul_eq_zero.mp zero).resolve_left pc.ne'
    rw [← mul_assoc] at fz
    have high : 1 < t*h := by
      by_contra! le
      exact (law.1 _ ⟨mul_pos (mul_pos pt p) pi_pos,
        mul_le_of_le_one_left pi_pos.le le⟩).ne' fz
    have lo := Nat.floor_le (mul_pos pt p).le
    have hi := Nat.lt_floor_add_one (t*h)
    cases e : ⌊t*h⌋₊ with
    | zero => rw [e,Nat.cast_zero,zero_add] at hi; exact (high.asymm hi).elim
    | succ n =>
      have ne : ((n+1 : ℕ):ℝ) ≠ t*h := fun l =>
        law.2.1 (n+1) (by omega) (by rw [l,fz])
      rw [e] at lo hi
      have inside : t*h ∈ Ioo ((n:ℝ)+1) ((n:ℝ)+2) := by
        simpa only [mem_Ioo,Nat.cast_succ,add_assoc,one_add_one_eq_two] using
          And.intro (lt_of_le_of_ne lo ne) hi
      refine ⟨n,(br n).2.2.2 t inside ?_⟩
      rw [eq,Complex.ofReal_re,← mul_assoc t h,fz,mul_zero]
  · rintro ⟨n,rfl⟩
    have re := (br n).2.1
    rw [eq,Complex.ofReal_re] at re
    rw [eq,re,Complex.ofReal_zero]

theorem bands_of_chords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set E} {h : E → ℝ} {Z : E → ℝ → ℂ}
    (op : IsOpen U) (cont : Continuous h)
    (an : AnalyticOnNhd ℝ (fun p : E × ℝ => (Z p.1 p.2).re) univ)
    (ch : ∀ u ∈ U, ChordLaw (Z u) (h u)) :
    ∃ B : Bands U h, (∀ n u, u ∈ U → BandRoot (Z u) (h u) n (B.r n u)) ∧
      ∀ u ∈ U, ∀ t : ℝ, 0 < t → (Z u t = 0 ↔ ∃ n, t = B.r n u) := by
  classical
  let r (n : ℕ) (u : E) := if hu : u ∈ U then ((ch u hu).root n).choose else 0
  have br (n : ℕ) (u : E) (hu : u ∈ U) : BandRoot (Z u) (h u) n (r n u) := by
    simp only [r,hu,↓reduceDIte]
    exact ((ch u hu).root n).choose_spec
  have ar (n : ℕ) : AnalyticOnNhd ℝ (r n) U :=
    analytic_branch op an cont (a := (n:ℝ)+1) (b := (n:ℝ)+2) (br n)
  refine ⟨⟨r,fun u hu => (ch u hu).1,ar,fun n u hu => ?_⟩,br,?_⟩
  · exact ⟨(br n u hu).1.1.le,(br n u hu).1.2.le⟩
  · exact fun u hu _ pt => (ch u hu).exhaust (fun n => br n u hu) pt

end Matheron.Spectrum
