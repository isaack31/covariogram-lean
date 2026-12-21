import SupportDifferentiation

/-! A surface-null exception at the rear remains negligible at every
positive derivative, outside a front-null set. No absolute continuity
of the full reflected measure is assumed. -/
open Set MeasureTheory Filter Metric Matheron.Surface
open scoped ENNReal Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Axes" => OrthonormalBasis (Fin 2) ℝ X
variable {D : Set X} {p n : X}

variable {hd : Body D} {b : Axes} {G : AngularPatch (surface (body hd))} {θ : ℝ≥0∞}

theorem DeficitOn.rear_ae (d : DeficitOn hd b G θ) {P : X → Prop}
    (good : ∀ᵐ n ∂surface (body hd), P n) :
    ∀ᵐ n ∂(surface (body hd)).restrict G.start, ∀ a, 0 < a →
      OpenRatio (chartMass (surface (body hd)) b) (rearMass (surface (body hd)) b)
        (tilt b n) a → P (-n) := by
  let μ := surface (body hd)
  let m := chartMass μ b
  let m' := rearMass μ b
  let C := tilt b '' G.start
  let j (t : ℝ) := - (‖slopeDir b t‖⁻¹ • slopeDir b t)
  have mj : Measurable j := by unfold j slopeDir; fun_prop
  have inv (n : X) (hn : n ∈ G.start) : j (tilt b n) = -n := by
    have pos : 0 < ⟪b 0,n⟫ := lt_of_lt_of_le (by norm_num) (d.2.2.2.1 n (G.sub hn)).1
    have one := mem_sphere_zero_iff_norm.mp (d.2.2.1 (G.sub hn))
    have h : ⟪b 0,n⟫ • slopeDir b (tilt b n) = n := tilt_axis b n pos
    have z := congrArg norm h
    rw [norm_smul,Real.norm_of_nonneg pos.le,one] at z
    unfold j
    rw [← eq_inv_of_mul_eq_one_left z,h]
  have mt := tilt_measurable b
  obtain ⟨mc,_,atoms⟩ := d.chart_transfer mt
  obtain ⟨N,sub,mn,zero⟩ := exists_measurable_superset_of_null (ae_iff.mp good)
  let T := C ∩ j ⁻¹' N
  have null : m' T = 0 := by
    rw [show m' = rearMass (surface (body hd)) b from rfl,
      (d.chart_apply mt (show T ⊆ C from inter_subset_left) (mc.inter (mn.preimage mj))).2]
    apply measure_mono_null _ zero
    intro w hw
    change -w ∈ (tilt b ⁻¹' T) ∩ G.start at hw
    have bad : j (tilt b (-w)) ∈ N := hw.1.2
    rwa [inv (-w) hw.2,neg_neg] at bad
  have test : ∀ᵐ t ∂m.restrict C, ∀ a, 0 < a → OpenRatio m m' t a → t ∉ T := by
    filter_upwards [ae_restrict_mem mc,ae_restrict_of_ae
      (ae_ratio_zero_of_null (μ := m) null)] with t ht h
    exact fun a pa ratio bad => pa.ne' (h bad (atoms t ht).1 a pa.le ratio)
  filter_upwards [ae_restrict_mem G.compact.measurableSet,d.lift_ae test] with n hn ht
  intro a pa ratio
  by_contra no
  apply ht a pa ratio
  refine ⟨mem_image_of_mem _ hn,?_⟩
  change j (tilt b n) ∈ N
  rw [inv n hn]
  exact sub no

end Matheron.Contact.Facet
