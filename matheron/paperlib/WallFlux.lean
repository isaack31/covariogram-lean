import WallProjection
import WallOdd

open Set Metric MeasureTheory Filter ConvexBody
open scoped Pointwise RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Wall
open Mean Surface

variable {H : Set Four} {h : Body H} (B : BoundaryFrame h) (e : Four ≃ₗ[ℝ] Product)
    {q : Body (base (e '' H))} (D : BoundaryFrame q)

theorem cut_int (C : ConvexBody Four) :
    Integrable (fun u => cutoff (proj e) C (B.dir u)) B.law :=
  (B.bounded_test (μ := B.law) (support_continuous C)).indicator
    ((closed_horizontal (proj e)).measurableSet.preimage B.measurable_dir)

theorem weight_int (k : IsCompact H) (C : ConvexBody Plane) :
    Integrable (fun v => fibre (e '' H) (D.point v) * C.innerSupportFun (D.dir v)) D.law := by
  have l : IsCompact (e '' H) := k.image e.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨A,b⟩ := fibre_bounded l
  have i := D.bounded_test (μ := D.law) (support_continuous C)
  refine (i.norm.const_mul A).mono' (((fibre_meas l).comp
    D.point.continuous.measurable).aestronglyMeasurable.mul i.1) (.of_forall fun v => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (b _) (norm_nonneg _)

theorem project_add (C T : ConvexBody Four) :
    project e (C+T) = project e C + project e T := by
  apply ConvexBody.ext
  rw [coe_add]
  change proj e '' ((C+T : ConvexBody Four) : Set Four) = _
  rw [coe_add,image_add]
  rfl

variable {d : ℝ} (jac : ∀ {A : Set Four}, IsCompact A → volume.real A = d * volume.real (e '' A))
include jac

/-- Subtracting a ball cancels the origin condition of the strip argument. -/
theorem projection_all (C : ConvexBody Four) :
    (∫ u, cutoff (proj e) C (B.dir u) ∂B.law) =
      d * ∫ v, fibre (e '' H) (D.point v) * (project e C).innerSupportFun (D.dir v) ∂D.law := by
  obtain ⟨x,hx⟩ := C.nonempty
  have o : (0 : Four) ∈ Metric.closedBall (0:Four) ‖x‖ := by simp
  let T : ConvexBody Four := ConvexBody.closedBall 0 ‖x‖ (norm_nonneg _)
  have z : 0 ∈ C+T := ⟨x,hx,-x,show -x ∈ Metric.closedBall (0:Four) ‖x‖ by simp,add_neg_cancel _⟩
  have a := projection B e D jac (C+T) z
  have b := projection B e D jac T o
  have add (u) : cutoff (proj e) (C+T) u = cutoff (proj e) C u + cutoff (proj e) T u := by
    by_cases h : u ∈ horizontal (proj e) <;> simp [cutoff,h,innerSupportFun_add]
  simp_rw [add,project_add,innerSupportFun_add,mul_add] at a
  rw [integral_add (cut_int B e C) (cut_int B e T),
    integral_add (weight_int e D h.compact _) (weight_int e D h.compact _),mul_add,b] at a
  exact add_right_cancel a

def skew {n : ℕ} (C : ConvexBody (EuclideanSpace ℝ (Fin n))) :=
  supportTest (-C) - supportTest C

include B
/-- Odd localization and projection give the signed variation with the
outward normal convention. The boundary law parametrizes arc length. -/
theorem flux (a : Confined h (proj e)) :
    areaTest (surface (body h)) (skew (body h)) =
      d * ∫ v, fibre (e '' H) (D.point v) * skew (body q) (D.dir v) ∂D.law := by
  have odd : Antisymmetric (skew (body h)) := by
    intro x
    simp [skew,supportTest,innerSupportFun_neg]
  have sub (u) : (horizontal (proj e)).indicator (skew (body h)) u =
      cutoff (proj e) (-body h) u - cutoff (proj e) (body h) u := by
    by_cases hx : u ∈ horizontal (proj e) <;> simp [cutoff,hx,skew,supportTest]
  have y : project e (body h) = body q := ConvexBody.ext (proj_base e H)
  have x : project e (-body h) = -body q := by
    rw [← y]
    apply ConvexBody.ext
    rw [coe_neg]
    change proj e '' ((-body h : ConvexBody Four) : Set Four) = _
    rw [coe_neg,image_neg]
    rfl
  rw [localize B (proj e) a _ odd]
  simp_rw [sub]
  rw [integral_sub (cut_int B e _) (cut_int B e _),projection_all B e D jac,
    projection_all B e D jac,x,y,← mul_sub,← integral_sub (weight_int e D h.compact _)
      (weight_int e D h.compact _)]
  simp only [← mul_sub,skew,ContinuousMap.sub_apply,supportTest,ContinuousMap.coe_mk]

end Matheron.Wall
