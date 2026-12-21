import Scaling
import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchel
import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure

open MeasureTheory Set Metric ConvexBody
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Surface

/-! The canonical surface measures and the strict comparisons. This
extension is checked together with the original reduction on Lean 4.36. -/

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1

/-- View the area measure on the sphere as a measure on the ambient space. -/
def surface (K : ConvexBody V) : Measure V :=
  Measure.map (fun x : S => x.val) (areaMeasure (n - 1) K)

instance (K : ConvexBody V) : IsFiniteMeasure (surface K) := by
  unfold surface
  infer_instance

theorem areaTest_surface (K : ConvexBody V) (f : C(V, ℝ)) :
    areaTest (surface K) f = ∫ u : S, f u.val ∂areaMeasure (n - 1) K := by
  change (∫ u in S, f u ∂surface K) = _
  rw [← integral_indicator isClosed_sphere.measurableSet, surface,
    integral_map measurable_subtype_coe.aemeasurable
      (f.continuous.aestronglyMeasurable.indicator isClosed_sphere.measurableSet)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => indicator_of_mem u.property _)

private theorem strict_mixed (hn : 2 ≤ n) (A B : ConvexBody V)
    (ha : (interior (A : Set V)).Nonempty) (hb : (interior (B : Set V)).Nonempty)
    (vol : volume (A : Set V) = volume (B : Set V))
    (bad : ¬ ∃ x : V, A = x +ᵥ B) :
    quermassintegralMixed 0 B < mixedQuermassintegral 0 A B := by
  have hn1 : 1 ≤ n := by omega
  have equal : quermassintegralMixed 0 A = quermassintegralMixed 0 B := by
    rw [quermassintegralMixed_zero hn1, quermassintegralMixed_zero hn1, Measure.real,
      Measure.real, vol]
  have lt : quermassintegralMixed (n - n) A ^ (n - 1) * quermassintegralMixed (n - n) B <
      mixedQuermassintegral (n - n) A B ^ n := by
    refine lt_of_le_of_ne (quermassintegralMixed_genMinkowski hn le_rfl A B) ?_
    intro e
    have hom := (quermassintegralMixed_genMinkowski_eq_iff hn le_rfl ha hb).mp e.symm
    exact bad (isTranslateSet_coe_iff.mp
      (isTranslateSet_of_isHomotheticSet_of_quermassintegralMixed_eq hn1 le_rfl hb hom
        (by simpa only [Nat.sub_self] using equal)))
  rw [Nat.sub_self, equal, ← pow_succ, Nat.sub_add_cancel hn1] at lt
  exact lt_of_not_ge fun h => lt.not_ge (pow_le_pow_left₀ (mixedQuermassintegral_nonneg 0 A B) h n)

private theorem mixed_test (hn : 2 ≤ n) (A B : ConvexBody V) (v : V)
    (f : C(V, ℝ)) (hf : ∀ u, f u = (v +ᵥ B).innerSupportFun u) :
    (n : ℝ)⁻¹ * areaTest (surface A) f = mixedQuermassintegral 0 A B := by
  have h := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (i := n)
    (by omega) le_rfl A (v +ᵥ B)
  rw [Nat.sub_self] at h
  rw [areaTest_surface]
  simp_rw [hf]
  rw [← h]
  simpa only [zero_vadd] using mixedQuermassintegral_vadd 0 (0 : V) v A B

variable {K L : Set (EuclideanSpace ℝ (Fin n))}

def body (hK : Body K) : ConvexBody V :=
  ⟨K, hK.convex, hK.compact, hK.full.mono interior_subset⟩

private theorem support_body (hK : Body K) (c u : V) :
    hK.support c u = (-c +ᵥ body hK).innerSupportFun u := by
  have h := hK.support_shift 1 c
  rw [one_smul, one_smul] at h
  rw [h, innerSupportFun_vadd, inner_neg_left, real_inner_comm u c]
  have u0 : hK.support 0 u = (body hK).innerSupportFun u := by
    change supportValue K 0 u = sSup ((fun x => ⟪x, u⟫) '' K)
    simp only [supportValue, sub_zero, real_inner_comm u]
  change hK.support 0 u - ⟪u, c⟫ = _
  rw [u0, sub_eq_neg_add]

private theorem reflected_support (hK : Body K) (c u : V) :
    reflect (hK.support c) u = (c +ᵥ -(body hK)).innerSupportFun u := by
  rw [reflect_apply, support_body, innerSupportFun_vadd, innerSupportFun_vadd,
    innerSupportFun_neg, inner_neg_left, inner_neg_right, neg_neg]

/-- The reflected inequality only needs the second obstruction to
equivalence. In particular it applies to a body compared to itself
when the body has no centre of symmetry. -/
theorem strict_reflection (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (vol : volume K = volume L) (bad : ¬ ∃ x, ∀ y, y ∈ K ↔ x-y ∈ L) (c : V) :
    areaTest (surface (body hK)) (hK.support c) <
      areaTest (surface (body hL)) (reflect (hK.support c)) := by
  let A := body hL
  let B := body hK
  have negvol : volume ((-B : ConvexBody V) : Set V) = volume K := by
    let _ : (volume : Measure V).IsNegInvariant :=
      ⟨(LinearIsometryEquiv.neg ℝ (E := V)).measurePreserving.map_eq⟩
    rw [coe_neg, Measure.measure_neg]
    rfl
  have negfull : (interior ((-B : ConvexBody V) : Set V)).Nonempty := by
    obtain ⟨x, hx⟩ := hK.full
    have sub : (fun y : V => -y) ⁻¹' interior K ⊆ ((-B : ConvexBody V) : Set V) :=
      fun _ hy => ConvexBody.mem_neg.mpr (interior_subset hy)
    exact ⟨-x, interior_maximal sub (isOpen_interior.preimage continuous_neg)
      (by simpa only [mem_preimage, neg_neg] using hx)⟩
  have pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  have base := mixed_test hn B B (-c) _ (support_body hK c)
  rw [mixedQuermassintegral_self] at base
  have eq : quermassintegralMixed 0 B = quermassintegralMixed 0 (-B) := by
    have hn1 : 1 ≤ n := by omega
    rw [quermassintegralMixed_zero hn1, quermassintegralMixed_zero hn1, Measure.real,
      Measure.real, negvol]
    rfl
  apply (mul_lt_mul_iff_right₀ pos).mp
  rw [base, eq, mixed_test hn A (-B) c _ (reflected_support hK c)]
  apply strict_mixed hn A (-B) hL.full negfull (vol.symm.trans negvol.symm)
  rintro ⟨x, hx⟩
  apply bad
  refine ⟨x, fun y => ?_⟩
  change y ∈ B ↔ x - y ∈ A
  rw [hx, ConvexBody.mem_vadd, ConvexBody.mem_neg, sub_eq_add_neg, neg_add_cancel_left,
    neg_neg]

/-- Minkowski's inequality with its equality case, once with K, once
with −K. The very same two measures are used in both tests. -/
theorem strictTests (hn : 2 ≤ n) (hK : Body K) (hL : Body L) :
    StrictTests hK L (surface (body hK)) (surface (body hL)) := by
  intro vol bad c
  let A := body hL
  let B := body hK
  have pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  have base := mixed_test hn B B (-c) _ (support_body hK c)
  rw [mixedQuermassintegral_self] at base
  constructor
  · apply (mul_lt_mul_iff_right₀ pos).mp
    rw [base, mixed_test hn A B (-c) _ (support_body hK c)]
    apply strict_mixed hn A B hL.full hK.full vol.symm
    rintro ⟨x, hx⟩
    apply bad
    left
    refine ⟨x, fun y => ?_⟩
    change y ∈ B ↔ y + x ∈ A
    rw [hx, ConvexBody.mem_vadd, add_comm y x, neg_add_cancel_left]
  exact strict_reflection hn hK hL vol (fun e => bad (.inr e)) c

/-- The remaining boundary moments are for the actual surface measures.
There is no hypothesis on strict comparisons or even tests. -/
theorem uniqueness_of_moments (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L)
    (moments : ∀ c d, BoundaryMoments hK hL (surface (body hK)) (surface (body hL)) c d)
    (bound : diam K ≤ 2 * Real.sqrt 2 * inradius K) : Equivalent K L := by
  have _ : NeZero n := ⟨by omega⟩
  refine uniqueness_of_bridge hK hL ?_ eq bound
  exact fun _ => ⟨surface (body hK), surface (body hL), inferInstance, inferInstance,
    strictTests hn hK hL, moments⟩

theorem uniqueness_of_factors (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L)
    (data : FactorData hK hL (surface (body hK)) (surface (body hL)))
    (bound : diam K ≤ 2 * Real.sqrt 2 * inradius K) : Equivalent K L :=
  uniqueness_of_moments hn hK hL eq (moments_of_factors hK hL data) bound

end Matheron.Surface
