import DensityLimit
import SingleSlice

/-! Compare an actual slab and a chord profile by taking their
limits at each fixed positive damping. The hypotheses on the two
densities are pointwise in depth and independent of the damping. -/
open Set MeasureTheory Filter Matheron.Contact.Tangential
open scoped Topology
noncomputable section
namespace Matheron.Contact

structure SectionTrace (A : ℕ → SlabChart) (a : ℕ → ℝ)
    (H : ℝ → ℝ) (b : ℝ) (ζ m : ℂ) : Prop where
  scale : 0 < b
  mass : m ≠ 0
  freq : Tendsto (fun j => (b:ℂ) * (a j + Complex.I)) atTop (𝓝 ζ)
  sections : ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)),
    Tendsto (fun j => (A j).weighted (b*u)) atTop (𝓝 (m * (H u:ℂ)))

variable {A : ℕ → SlabChart} {W a G : ℕ → ℝ} {q C L b : ℝ}
  {F : ℕ → ℝ → ℝ} {H : ℝ → ℝ} {ζ m : ℂ}

theorem SectionTrace.compare (tr : SectionTrace A a H b ζ m)
    (sl : PoleSections A W a q C L G)
    (growth : ∃ D ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ u > (0:ℝ), |F j u| ≤ D*(1+u))
    (mf : ∀ j, Measurable (F j))
    (lim : ∀ u > 0, Tendsto (fun j => F j u) atTop (𝓝 (H u)))
    (re : 0 ≤ ζ.re) (small : ‖ζ‖ ≤ 1) :
    ∃ B > (0:ℝ), ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ d : ℝ, d ≤ B ∧ Tendsto (fun j =>
      ‖normalizedLaplace (F j) (ζ+ρ)‖ -
        d * ‖((A j).attenuate (a j+b⁻¹*ρ)).total‖) atTop (𝓝 0) := by
  have pm := norm_pos_iff.mpr tr.mass
  have pb := tr.scale
  refine ⟨4 / (b*‖m‖),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with ρ hρ lt
  have pr : 0 < ρ := hρ
  have lr : ρ < 1 := lt
  let z := ζ + (ρ:ℂ)
  have pz : 0 < z.re := by
    rw [show z = ζ+(ρ:ℂ) from rfl,Complex.add_re,Complex.ofReal_re]
    exact add_pos_of_nonneg_of_pos re pr
  have top : ‖z‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real,Real.norm_of_nonneg pr.le]
    linarith
  refine ⟨‖z‖^2 / (b*‖m‖),div_le_div_of_nonneg_right
    (by nlinarith [norm_nonneg z]) (by positivity),?_⟩
  obtain ⟨D,pD,grow⟩ := growth
  let I := ∫ u in Ioi (0:ℝ), (H u:ℂ) * decay z u
  have ch : Tendsto (fun j => normalizedLaplace (F j) z) atTop (𝓝 (z^2*I)) := by
    apply Tendsto.const_mul
    refine density_limit (F := fun j u => (F j u : ℂ)) pD
      (Eventually.of_forall fun j => Complex.continuous_ofReal.measurable.comp (mf j))
      ?_ ?_ (tendsto_const_nhds (x := z)) pz
    · filter_upwards [grow] with j g
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact g u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (Complex.continuous_ofReal.tendsto _).comp (lim u hu)
  have ms : ∀ᶠ j in atTop, Measurable (fun u => (A j).weighted (b*u)) := by
    filter_upwards [sl.valid] with j hj
    exact (SlabChart.measurable_weighted hj.1.compact).comp (measurable_const.mul measurable_id)
  obtain ⟨N,pN,dom⟩ := sl.weighted pb
  have bd : ∀ᶠ j in atTop, ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)),
      ‖(A j).weighted (b*u)‖ ≤ N*(1+u) :=
    dom.mono fun _ h => (ae_restrict_mem measurableSet_Ioi).mono fun u p => h u p
  have phys : Tendsto (fun j => ((A j).attenuate (a j+b⁻¹*ρ)).total) atTop
      (𝓝 ((b:ℂ)*(m*I))) := by
    have d := density_limit pN ms bd tr.sections (tr.freq.add_const (ρ:ℂ)) pz
    have id : m * I = ∫ u in Ioi (0:ℝ), m * (H u:ℂ) * decay z u := by
      unfold I
      simp only [mul_assoc,integral_const_mul]
    rw [id]
    refine (d.const_mul (b:ℂ)).congr' ?_
    filter_upwards [sl.valid] with j hj
    exact (SlabChart.scaled_laplace hj.1.compact (fun z hz => (hj.2.2 z hz).1) pb _ _).symm
  have res := ch.norm.sub (phys.norm.const_mul (‖z‖^2 / (b*‖m‖)))
  have eq : ‖z^2*I‖ - ‖z‖^2 / (b*‖m‖) * ‖(b:ℂ)*(m*I)‖ = 0 := by
    rw [norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg pb.le]
    field_simp
    ring
  rw [eq] at res
  exact res

end Matheron.Contact
