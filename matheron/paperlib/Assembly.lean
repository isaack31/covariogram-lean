import Continuation

open MeasureTheory Set Metric Filter
open scoped FourierTransform RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L C : Set E}

/-! From two factorizations on real frequencies and compact inverse
transforms to the localized Fourier pair used by the diameter criterion. -/

variable {α β : E → E → ℂ} {p q : E → E → ℝ}

/-- The factorization at zero shift is for the indicator itself.
For nonzero shifts we require only a compact inverse on C. -/
structure RealShifts (K C : Set E) (α β : E → E → ℂ) : Prop where
  subset : K ⊆ C
  product : ∀ ξ, 𝓕 (tilted K (fun _ => 1) 0) ξ = α ξ 0 * β ξ 0
  inverse : ∀ w : E, w ≠ 0 → ∃ f : E → ℝ, MemLp f 2 (volume.restrict C) ∧
    ∀ ξ, 𝓕 (tilted C f 0) ξ = α ξ w * β ξ (-w)

/-- All tilts on the original common domain. -/
structure CoarseFamily (K C : Set E) (α β : E → E → ℂ) (p : E → E → ℝ) : Prop where
  zero : ∀ u, p 0 u = K.indicator (fun _ => (1 : ℝ)) u
  square : ∀ w, MemLp (p w) 2 (volume.restrict C)
  formula : ∀ x w ξ, 𝓕 (tilted C (p w) x) ξ = α ξ (x + w) * β ξ (x - w)

theorem RealShifts.extend (hK : Body K) (hC : Body C)
    (a : EntireLines α) (b : EntireLines β) (h : RealShifts K C α β) :
    ∃ p, CoarseFamily K C α β p := by
  have inv (w : E) : ∃ f : E → ℝ,
      (w = 0 → ∀ u, f u = K.indicator (fun _ => (1 : ℝ)) u) ∧
      MemLp f 2 (volume.restrict C) ∧
      ∀ ξ, 𝓕 (tilted C f 0) ξ = α ξ w * β ξ (-w) := by
    by_cases hw : w = 0
    · subst w
      let _ : IsFiniteMeasure (volume.restrict C) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact hC.compact.measure_lt_top⟩
      refine ⟨K.indicator (fun _ => 1), fun _ _ => rfl,
        (memLp_const (1 : ℝ)).indicator hK.compact.measurableSet.nullMeasurableSet, ?_⟩
      intro ξ
      have ex : tilted C (K.indicator fun _ => 1) 0 = tilted K (fun _ => 1) 0 := by
        funext u
        by_cases hk : u ∈ K
        · simp [tilted, hk, h.subset hk]
        by_cases hc : u ∈ C <;> simp [tilted, hk, hc]
      rw [ex, neg_zero, h.product]
    · obtain ⟨f, int, eq⟩ := h.inverse w hw
      exact ⟨f, fun hw' => (hw hw').elim, int, eq⟩
  choose p zero sq form using inv
  exact ⟨p, zero 0 rfl, sq, fun x w ξ => extend_frequency hC (sq w) a b w (form w) x ξ⟩

theorem CoarseFamily.restrict (hK : Body K) (hC : Body C) (sub : K ⊆ C)
    (hp : CoarseFamily K C α β p) (hq : ∀ x, MemLp (q x) 2 (volume.restrict C))
    (weight : WeightIdentity C C p q) : FourierFamily K α β p := by
  refine ⟨fun u hu => (hp.zero u).trans (indicator_of_mem hu _),
    fun w => (hp.square w).mono_measure (Measure.restrict_mono_set _ sub), ?_⟩
  intro x w ξ
  have out (u) (_ : u ∈ C) (hk : u ∉ K) : p 0 u = 0 :=
    (hp.zero u).trans (indicator_of_notMem hk _)
  rw [fourier_restrict hC sub (weight.localize hK hC hp.square hq out w), hp.formula]

def Hermitian (α : E → E → ℂ) : Prop :=
  ∀ ξ x, α (-ξ) x = starRingEnd ℂ (α ξ x)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Hermitian.real_zero (a : Hermitian α) (x : E) : ↑(α 0 x).re = α 0 x := by
  apply Complex.conj_eq_iff_re.mp
  simpa only [neg_zero] using (a 0 x).symm

/-- Only the regularity of the factors on the imaginary axis is
needed for logarithms. Positivity on that axis is a consequence. -/
structure CompactFactors (K L C : Set E) (α β : E → E → ℂ) : Prop where
  entireA : EntireLines α
  entireB : EntireLines β
  realA : Hermitian α
  realB : Hermitian β
  normalized : α 0 0 = 1
  smoothA : ContDiff ℝ 1 (fun x => (α 0 x).re)
  smoothB : ContDiff ℝ 1 (fun x => (β 0 x).re)
  first : RealShifts K C α β
  second : RealShifts L C α (reverseFactor β)

theorem CompactFactors.localize (hK : Body K) (hL : Body L) (hC : Body C)
    (h : CompactFactors K L C α β) :
    ∃ p q, FourierFamily K α β p ∧ FourierFamily L α (reverseFactor β) q := by
  obtain ⟨p, hp⟩ := h.first.extend hK hC h.entireA h.entireB
  obtain ⟨q, hq⟩ := h.second.extend hL hC h.entireA h.entireB.reverse
  have weight : WeightIdentity C C p q := by
    apply weight_of_modulus hC hC hp.square hq.square
    intro x w ξ
    rw [hp.formula, hq.formula, reverseFactor, neg_sub, h.realB, add_comm w x,
      norm_mul, norm_mul, Complex.norm_conj]
  exact ⟨p, q, hp.restrict hK hC h.first.subset hq.square weight,
    hq.restrict hL hC h.second.subset hp.square weight.symm⟩

theorem CompactFactors.positive (hK : Body K) (h : CompactFactors K L C α β)
    (k : FourierFamily K α β p) (x : E) :
    0 < (α 0 x).re ∧ 0 < (β 0 x).re := by
  have prod (u : E) : 0 < (α 0 u).re * (β 0 u).re := by
    have eq : (α 0 u).re * (β 0 u).re = laplace K u := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_mul, h.realA.real_zero, h.realB.real_zero]
      have id := k.formula u 0 0
      rw [add_zero, sub_zero, fourier_tilted_zero hK] at id
      rw [← id]
      congr 1
      exact setIntegral_congr_fun hK.compact.measurableSet fun y hy => by
        rw [k.zero y hy, mul_one]
        rfl
    rw [eq]
    exact hK.laplace_pos u
  have pos : 0 < (α 0 x).re := by
    by_contra! neg
    obtain ⟨y, hy⟩ := intermediate_value_univ x 0 h.smoothA.continuous
      (show (0:ℝ) ∈ Icc (α 0 x).re (α 0 0).re from ⟨neg, by simp [h.normalized]⟩)
    change (α 0 y).re = 0 at hy
    have bad := prod y
    rw [hy, zero_mul] at bad
    exact lt_irrefl _ bad
  exact ⟨pos, pos_of_mul_pos_right (prod x) pos.le⟩

theorem CompactFactors.assemble (hK : Body K) (hL : Body L) (hC : Body C)
    (h : CompactFactors K L C α β) :
    ∃ A B : C(E, ℝ), FourierPair K L A B ∧
      (∀ x, A x = Real.log (α 0 x).re) ∧ (∀ x, B x = Real.log (β 0 x).re) := by
  obtain ⟨p,q,k,l⟩ := h.localize hK hL hC
  have pos := h.positive hK k
  have sa := h.smoothA.log (fun x => (pos x).1.ne')
  have sb := h.smoothB.log (fun x => (pos x).2.ne')
  refine ⟨⟨_, sa.continuous⟩, ⟨_, sb.continuous⟩,
    ⟨sa, sb, α, β, p, q, ?_, ?_, h.realB, k, l⟩, fun _ => rfl, fun _ => rfl⟩
  · intro x
    exact (h.realA.real_zero x).symm.trans (congrArg Complex.ofReal (Real.exp_log (pos x).1).symm)
  · intro x
    exact (h.realB.real_zero x).symm.trans (congrArg Complex.ofReal (Real.exp_log (pos x).2).symm)

end Matheron
