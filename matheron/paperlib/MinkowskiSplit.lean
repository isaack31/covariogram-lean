import DiskConvex

open Set Metric MeasureTheory
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron
variable {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}
local notation "V" => EuclideanSpace ℝ (Fin n)

namespace Surface
open ConvexBody

/-- The two log factors have simultaneous sublinear limits, and the
odd tests apply to the same functions. -/
structure SelectedRates (hK : Body K) (hL : Body L) (a b : C(V,ℝ)) : Prop where
  left : SublinearRate a
  right : SublinearRate b
  rates : RatePair hK hL (surface (body hK)) (surface (body hL)) a b
  factors : ∃ (f g : (V →L[ℝ] ℂ) → ℂ) (k : ℕ → ℕ), Liu.Factorization K L f g ∧
    StrictMono k ∧ Liu.AxisGrowth f k a ∧ Liu.AxisGrowth g k b

theorem selected_rates (hn : 1 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) :
    ∃ a b : C(V,ℝ), SelectedRates hK hL a b := by
  obtain ⟨f,g,h⟩ := Liu.factorization hK hL eq
  obtain ⟨k,a,b,hk,x,y,r⟩ := joint_growth hn hK hL eq h
  have da := Liu.axis_disk hK hk h.analyticA h.analyticB h.typeA h.typeB h.hermitianA
    h.left x y r.sum
  have db := Liu.axis_disk hK hk h.analyticB h.analyticA h.typeB h.typeA h.hermitianB
    (fun v => (h.left v).trans (mul_comm _ _)) y x
    (fun u => (r.sum u).trans (add_comm _ _))
  refine ⟨a,b,?_,?_,r,f,g,k,h,hk,x,y⟩
  · obtain ⟨_,_,fa⟩ := x
    exact ⟨fa.scale,da.subadditive fa.scale⟩
  · obtain ⟨_,_,fb⟩ := y
    exact ⟨fb.scale,db.subadditive fb.scale⟩

theorem sublinear_rates (hn : 1 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) :
    ∃ a b : C(V,ℝ), SublinearRate a ∧ SublinearRate b ∧
      RatePair hK hL (surface (body hK)) (surface (body hL)) a b := by
  obtain ⟨a,b,h⟩ := selected_rates hn hK hL eq
  exact ⟨a,b,h.left,h.right,h.rates⟩

end Surface

/-- In every dimension an ambiguous pair admits a sum/difference
representation with the opposite summands flat in each sign class. -/
theorem covariogram_split (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L) :
    ∃ (U T : Set V) (a b : C(V,ℝ)), SublinearRate a ∧ SublinearRate b ∧
      CrossContacts K U T ∧ K = summand a + summand b ∧ L = summand a - summand b ∧
      (∀ u ∈ U, ∀ x ∈ summand b, ∀ y ∈ summand b, ⟪u,x⟫ = ⟪u,y⟫) ∧
      (∀ v ∈ T, ∀ x ∈ summand a, ∀ y ∈ summand a, ⟪v,x⟫ = ⟪v,y⟫) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a,b,ha,hb,r⟩ := Surface.sublinear_rates (by omega) hK hL eq
  obtain ⟨U,T,d⟩ := r.split (Surface.evenTests_of_covariogram hK hL eq) ha hb
    (Surface.strictTests hn hK hL (by simpa using congrFun eq 0) bad)
  exact ⟨U,T,a,b,ha,hb,d⟩

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "Plane" => ℝ × ℝ

/-- Necessity in dimension four. No assumption of regularity, prior
factorization or diameter bound. -/
theorem product_four {K L : Set E₄} (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L) :
    ∃ (e : E₄ ≃ₗ[ℝ] (Plane × Plane)) (A B : Set Plane) (s t : Plane × Plane),
      (fun x => e x - s) '' K = A ×ˢ B ∧ (fun x => e x - t) '' L = A ×ˢ (-B) := by
  obtain ⟨_,_,_,_,_,_,c,sum,diff,l,r⟩ := covariogram_split (by decide) hK hL eq bad
  exact c.product_four hK sum diff l r

end Matheron
