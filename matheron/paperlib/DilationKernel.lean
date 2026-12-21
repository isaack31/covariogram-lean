import ChordRank
import TranslateRank
import PlaneCharts
import DualFourier
import CommonGerm
import TransformCoordinates

/-! The kernel H(z) = z² Z_P(zu) is entire. The factor z² accounts
for planar area, including the zero dilation. -/

open Set MeasureTheory Real Matheron.Corner Matheron.FourRays Matheron.Liu
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.DoubleTilt

local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {P : Set X}

def dilation (P : Set X) (u : X) (z : ℂ) :=
  z^2 * exponentialTransform P (z • axis u)

theorem dilation_entire (body : Body P) (u : X) : Differentiable ℂ (dilation P u) := by
  have an : Differentiable ℂ (exponentialTransform P) :=
    fun z => (transform_entire body z (mem_univ _)).differentiableAt
  unfold dilation
  fun_prop

theorem dilation_real (P : Set X) (u : X) (a : ℝ) :
    dilation P u a = ↑(a^2 * laplace P (a • u)) := by
  have eq : exponentialTransform P ((a:ℂ) • axis u) = (laplace P (a • u) : ℂ) := by
    unfold exponentialTransform laplace
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change Complex.exp ((a:ℂ) * (⟪u,x⟫:ℂ)) = ↑(Real.exp ⟪a • u,x⟫)
    rw [real_inner_smul_left,Complex.ofReal_exp,Complex.ofReal_mul]
  rw [dilation,eq,Complex.ofReal_mul,Complex.ofReal_pow]

theorem scale_laplace (body : Body P) (u : X) {a : ℝ} (pa : 0 ≤ a) :
    laplace (a • P) u = a^2 * laplace P (a • u) := by
  rcases pa.eq_or_lt with e|lt
  · subst a
    rw [zero_smul_set (body.full.mono interior_subset)]
    simp [laplace,show (0:Set X) = {0} from rfl]
  have h := Measure.setIntegral_comp_smul_of_pos volume (fun z => Real.exp ⟪u,z⟫) P lt
  simp only [finrank_euclideanSpace_fin,smul_eq_mul,real_inner_smul_right] at h
  unfold laplace
  simp_rw [real_inner_smul_left]
  rw [h,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ lt.ne'),one_mul]

private theorem normalized_axis (body : Body P) (sym : -P = P) :
    ∃ (v : X) (e : X ≃L[ℝ] (ℝ × ℝ)) (r : ℝ), Panel (e '' P) ∧ 0 < r ∧
      ∀ t : ℝ, (dilation P v (t * Complex.I)).re =
        -r * (t^2 * profileRay (width (e '' P)) t) := by
  obtain ⟨u,hu⟩ := exists_ne (0:X)
  obtain ⟨_,e,linear,panel⟩ := panel_axis body sym hu
  let v := (supportValue P 0 u)⁻¹ • u
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨r,pr,lin⟩ := Fibre.linear_laplace_pos e
  refine ⟨v,e,r,panel,pr,fun t => ?_⟩
  let f : (ℝ × ℝ) →L[ℝ] ℂ :=
    ((t:ℂ)*Complex.I) • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have apply (p : ℝ × ℝ) : f p = ↑(t*p.1)*Complex.I := by
    change (t:ℂ) * Complex.I * (p.1:ℂ) = _
    rw [Complex.ofReal_mul]
    ring
  have eq : (t * Complex.I) • axis v = f.comp e.toContinuousLinearMap := by
    ext1 x
    change (t:ℂ)*Complex.I * (⟪v,x⟫:ℂ) = f (e x)
    rw [apply,linear,div_eq_inv_mul,show ⟪v,x⟫ = _ from real_inner_smul_left _ _ _,
      Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul]
    ring
  rw [dilation,eq,lin body.compact]
  unfold Fibre.laplace
  simp_rw [apply]
  rw [panel.transform,mul_pow,Complex.I_sq]
  simp only [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.neg_re,Complex.one_re,Complex.neg_im,Complex.one_im,
    neg_zero,zero_mul,sub_zero]
  unfold profileRay
  ring

variable {ι κ : Type} {a : ι → ℝ} {b : κ → ℝ}

/-- Two uncountable sets of homothetic scales cannot give a
finite-rank matrix in every real direction unless P is polygonal. -/
theorem polygon_of_rank (body : Body P) (sym : -P = P)
    (left : ¬ (range a).Countable) (right : ¬ (range b).Countable)
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (rank : ∀ u : X, ∃ (v : ι → V) (w : κ → V →ₗ[ℝ] ℂ),
        ∀ i j, dilation P u (a i + (b j : ℂ)) = w j (v i)) :
    FiniteHull P := by
  obtain ⟨u,e,r,panel,pr,axis⟩ := normalized_axis body sym
  obtain ⟨v,w,eq⟩ := rank u
  obtain ⟨n,c,nz,last,rel⟩ := dependent_translates v w left right (dilation_entire body u) eq
    (fun j => (↑((j:ℝ)*π):ℂ)*Complex.I) (fun j => cos (j*π))
  obtain ⟨h,ρ,_,sf,hi,supp,rep⟩ := decreasing_profile
    (panel.concave.subset (Icc_subset_Icc (by norm_num) le_rfl) (convex_Icc _ _))
    panel.decreasing (fun _ _ => measureReal_nonneg)
  have test (t : ℝ) (st : sin t = 0) : (dilation P u (t * Complex.I)).re =
      (-r*2) * (∫ a, cos (t*a) - cos t ∂ρ) := by
    by_cases zero : t = 0
    · simp [zero,dilation]
    rw [axis,profile_as_chord rep,chord_transform h hi supp _ zero,st]
    ring
  apply FiniteHull.pull e
  obtain ⟨S,fs,car⟩ := finite_knots hi supp nz last (by
    intro t ht
    have e := congrArg Complex.re (rel (t*Complex.I))
    simp only [Complex.re_sum,Complex.smul_re,smul_eq_mul,Complex.zero_re,
      ← add_mul,← Complex.ofReal_add] at e
    apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr pr.ne') (two_ne_zero : (2:ℝ) ≠ 0))
    rw [mul_zero,← e,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [test _ (by rw [sin_add,ht,sin_nat_mul_pi,mul_zero,zero_mul,add_zero]),mul_left_comm])
  exact panel.finite_hull_of_knots hi supp rep fs car

end Matheron.DoubleTilt
