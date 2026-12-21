import PhaseIncrement

/-! Compactness of both real displacement and phase, after any
prescribed extraction of a chord profile. -/
open Set Filter Matheron.Contact.Oscillation
open scoped Topology
noncomputable section
namespace Matheron.Contact

def PhaseSelection (w : ℕ → ℂ) (H : ℝ) : Prop :=
  ∀ k : ℕ → ℕ, StrictMono k → ∃ (φ : ℕ → ℕ) (u : ℝ) (ρ : ℂ),
    StrictMono φ ∧ ρ ≠ 0 ∧
    Tendsto (fun j => (w (k (φ j))).re) atTop (𝓝 u) ∧
    Tendsto (fun j => Real.exp (-(w (k (φ j))).re*H)) atTop (𝓝 ‖ρ‖) ∧
    Tendsto (fun j => E ((w (k (φ j))).im*H)) atTop (𝓝 (ρ/(‖ρ‖:ℂ)))

theorem phase_selection {w : ℕ → ℂ} {B : ℝ} (H : ℝ)
    (bd : ∀ᶠ j in atTop, |(w j).re| ≤ B) :
    PhaseSelection w H := by
  intro k mono
  let f (i : ℕ) := ((w (k i)).re,E ((w (k i)).im*H))
  let C := Icc (-B) B ×ˢ Metric.sphere (0:ℂ) 1
  have cmp : IsCompact C := isCompact_Icc.prod (isCompact_sphere _ _)
  have tail : ∀ᶠ j in atTop, f j ∈ C := by
    filter_upwards [mono.tendsto_atTop.eventually bd] with j hj
    exact ⟨abs_le.mp hj,Metric.mem_sphere.mpr (by simp [f])⟩
  obtain ⟨ψ,mψ,ok⟩ := extraction_of_frequently_atTop tail.frequently
  obtain ⟨⟨u,z⟩,mem,φ,mφ,lim⟩ := cmp.tendsto_subseq (x := f ∘ ψ) ok
  have unit : ‖z‖ = 1 := by simpa using Metric.mem_sphere.mp mem.2
  let a := Real.exp (-u*H)
  have pa : 0 < a := Real.exp_pos _
  have norm : ‖(a:ℂ)*z‖ = a := by
    rw [norm_mul,unit,mul_one,Complex.norm_real,Real.norm_of_nonneg pa.le]
  have re : Tendsto (fun j => (w (k (ψ (φ j)))).re) atTop (𝓝 u) :=
    (continuous_fst.tendsto (u,z)).comp lim
  refine ⟨ψ ∘ φ,u,a*z,mψ.comp mφ,norm_pos_iff.mp (pa.trans_eq norm.symm),re,?_,?_⟩
  · rw [norm]
    exact (re.neg.mul_const H).rexp
  rw [norm,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr pa.ne')]
  exact (continuous_snd.tendsto (u,z)).comp lim

end Matheron.Contact
