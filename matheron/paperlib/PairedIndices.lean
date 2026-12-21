import PlanarZeroSet
import BandComparison

/-! On a normalized line the negative frequency is read from the
opposite direction. Each sign has multiplicity one in the same factor. -/
open Set MeasureTheory Filter ConvexBody Matheron.Boundary Matheron.Liu
  Matheron.Mean Matheron.Spectrum
open scoped Real RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {A B : Figure} {a b w : X} {m : ℕ → ℕ}

private theorem flip_mult {C : Set X} {F : X → ℂ → ℂ} (f : RayFamily m C F) (z : ℂ) :
    mult (F (-w)) z = mult (F w) (-z) := by
  have eq : F (-w) = F w ∘ (fun u => -u) := by
    funext u
    simpa using f.scale w (-1) u
  have d : deriv (fun u : ℂ => -u) z ≠ 0 := by
    have h : HasDerivAt (fun u : ℂ => -u) (-1) z := (hasDerivAt_id' z).neg
    rw [h.deriv]
    norm_num
  rw [entire_mult (f.entire _),entire_mult (f.entire _),eq,
    analyticOrderAt_comp_of_deriv_ne_zero (by fun_prop) d]

namespace BranchData
variable (d : BranchData m A B a b)
    (np : Nonpolygon (A+B))

include np in
theorem radius_neg (hw : (A+B).innerSupportFun w = 1) (j : ℕ) :
    d.law.r j (-w) = d.law.r j w := by
  have hn := unit_opposite np.sym hw
  have hit := (d.law.roots (-w) (unit_nonzero hn) _ ((d.bands hn).pos j)).mpr ⟨j,rfl⟩
  apply (d.simple j w (unit_nonzero hw)).2.2.2
  · rw [hw,mul_one]
    exact d.bands hn j
  have eq : Spectrum.frequency (-w) (d.law.r j (-w)) = -Spectrum.frequency w (d.law.r j (-w)) := by
    rw [Spectrum.frequency,Spectrum.frequency,map_neg,smul_neg]
  rw [eq,← neg_laplace np.body.compact,np.sym] at hit
  exact congrArg Complex.re hit

include np in
theorem supported (hw : (A+B).innerSupportFun w = 1) :
    OnSites (d.F w) (fun j => d.law.r j w) ∧ OnSites (d.G w) (fun j => d.law.r j w) := by
  obtain ⟨H,_,_,eq⟩ := d.offset np.body w
  constructor <;> intro z hz <;>
    exact on_bands np.body np.sym d.law hw (d.bands hw) (by rw [eq z,hz]; simp)

include np in
private theorem both_signs {C : Set X} {F : X → ℂ → ℂ}
    (f : RayFamily m C F) (hw : (A+B).innerSupportFun w = 1) (j k : ℕ)
    (ord : ∀ u, (A+B).innerSupportFun u = 1 → mult (F u) (imaginary (d.law.r j u)) = k) :
    multiplicities (F w) (d.law.r j w) k := by
  refine ⟨ord w hw,?_⟩
  rw [← flip_mult f,← d.radius_neg np hw]
  exact ord _ (unit_opposite np.sym hw)

include np in
theorem paired {u v : X} (hu : (A+B).innerSupportFun u = 1)
    (hv : (A+B).innerSupportFun v = 1) (j : ℕ) :
    (multiplicities (d.F u) (d.law.r j u) 1 ∧ multiplicities (d.G v) (d.law.r j v) 0) ∨
    (multiplicities (d.F u) (d.law.r j u) 0 ∧ multiplicities (d.G v) (d.law.r j v) 1) := by
  rcases d.choice j with l|r
  · refine Or.inl ⟨d.both_signs np d.left hu j 1 ?_,d.both_signs np d.right hv j 0 ?_⟩
    · exact fun w hw => (l w (unit_nonzero hw)).order
    exact fun w hw => mult_off (d.right.entire w) (l w (unit_nonzero hw)).other
  refine Or.inr ⟨d.both_signs np d.left hu j 0 ?_,d.both_signs np d.right hv j 1 ?_⟩
  · exact fun w hw => mult_off (d.left.entire w) (r w (unit_nonzero hw)).other
  exact fun w hw => (r w (unit_nonzero hw)).order

include np in
/-- The normalized estimate of Corollary 98. The directions are
independently normalized by the support of the same centred sum. -/
theorem mixed_euler {u v : X} (hu : (A+B).innerSupportFun u = 1)
    (hv : (A+B).innerSupportFun v = 1) {t : ℝ} (ht : 0 < t) :
    oppositePair (d.F u) t * oppositePair (d.G v) t ≤ (Real.sinh t/t)^2 :=
  complementary_bound (d.bands hu) (d.bands hv) (d.supported np hu).1 (d.supported np hv).2
    (d.left.order u) (d.left.entire u) (d.left.origin u)
    (d.right.order v) (d.right.entire v) (d.right.origin v) (d.paired np hu hv) ht

end BranchData
end Matheron.DoubleTilt
