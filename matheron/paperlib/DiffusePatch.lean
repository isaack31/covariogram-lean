import OddAtoms

/-! Extract a compact set of unpaired nonatomic variation. Every
measurable subset has a uniform strict relative deficit on reflection. -/
open Set MeasureTheory Filter Metric Matheron.Surface
open scoped ENNReal Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
variable {D : Set X}

variable {μ : Measure X} [IsFiniteMeasure μ]

def DiffusePatch (μ : Measure X) : Prop :=
  ∃ (S : Set X) (θ : ℝ≥0∞), IsCompact S ∧ S ⊆ sphere (0:X) 1 ∧
    μ S ≠ 0 ∧ (∀ x ∈ S, μ {x} = 0 ∧ μ {-x} = 0) ∧ θ < 1 ∧
    ∀ T ⊆ S, MeasurableSet T → μ (-T) ≤ θ * μ T

theorem DiffuseExcess.patch (h : DiffuseExcess μ) : DiffusePatch μ := by
  obtain ⟨S,ms,sub,atoms,lt⟩ := h
  have pos := (bot_le : (0 : ℝ≥0∞) ≤ μ (-S)).trans_lt lt
  have iff' (t : ℝ≥0∞) := ENNReal.div_lt_iff (a := t) (b := μ S) (c := μ (-S))
    (.inl pos.ne') (.inl (measure_ne_top _ _))
  obtain ⟨θ,gt,small⟩ := exists_between ((iff' 1).mpr (by rwa [one_mul]))
  let ν := μ.map (Neg.neg : X → X)
  let σ := θ • μ
  have scaled (T : Set X) : σ T = θ * μ T := rfl
  have neg (T : Set X) (m : MeasurableSet T) : ν T = μ (-T) :=
    Measure.map_apply continuous_neg.measurable m
  have : IsFiniteMeasure σ := ⟨by
    rw [scaled]
    exact ENNReal.mul_lt_top (small.trans_le le_top) (measure_lt_top _ _)⟩
  obtain ⟨U,hu⟩ := exists_isHahnDecomposition ν σ
  have nz : μ (S ∩ U) ≠ 0 := by
    intro z
    have le := hu.ge_on_compl S
    rw [Measure.restrict_apply ms,Measure.restrict_apply ms] at le
    have p : σ S ≤ ν S := calc
      _ = σ (S ∩ U) + σ (S ∩ Uᶜ) := (measure_inter_add_sdiff S hu.measurableSet).symm
      _ = σ (S ∩ Uᶜ) := by rw [scaled (S ∩ U),z,mul_zero,zero_add]
      _ ≤ ν S := le.trans (measure_mono inter_subset_left)
    rw [neg _ ms,scaled] at p
    exact ((iff' θ).mp gt).not_ge p
  obtain ⟨C,c,k,low⟩ := (ms.inter hu.measurableSet).exists_isCompact_sdiff_lt
    (μ := μ) (measure_ne_top _ _) nz
  have pc : μ C ≠ 0 := by
    intro z
    have e := measure_inter_add_sdiff (μ := μ) (S ∩ U) k.measurableSet
    rw [inter_eq_self_of_subset_right c,z,zero_add] at e
    exact low.ne e
  refine ⟨C,θ,k,fun x hx => sub (c hx).1,pc,fun x hx => atoms x (c hx).1,small,?_⟩
  intro T t mt
  have le := hu.le_on T
  have tu : T ⊆ U := t.trans (c.trans inter_subset_right)
  rwa [Measure.restrict_apply mt,Measure.restrict_apply mt,inter_eq_self_of_subset_left tu,
    neg _ mt,scaled] at le

end Matheron.Contact.Facet
