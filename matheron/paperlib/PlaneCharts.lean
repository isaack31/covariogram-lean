import KnotHull
import SupportChart
import Mixing
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Linear coordinates and finite hulls of convex summands. -/
open Set Module Matheron.FourRays
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.FourRays

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : Set E}

/-- It suffices to split each generator of the sum once. -/
theorem FiniteHull.left (f : FiniteHull (A+B)) (a : Convex ℝ A)
    (b : Convex ℝ B) (k : IsCompact B) (ne : B.Nonempty) : FiniteHull A := by
  obtain ⟨S,fin,eq⟩ := f
  have split (s : S) : ∃ x ∈ A, ∃ y ∈ B, x+y = s.val := by
    have mem : s.val ∈ A+B := eq.symm ▸ subset_convexHull ℝ S s.property
    exact mem
  choose x hx y hy e using split
  have := fin.fintype
  have fx : (range x).Finite := finite_range x
  refine ⟨range x,fx,Subset.antisymm ?_ (convexHull_min (range_subset_iff.mpr hx) a)⟩
  apply Fibre.cancel_subset (fx.isCompact_convexHull ℝ) (convex_convexHull ℝ _) k ne
  rw [eq]
  refine convexHull_min ?_ ((convex_convexHull ℝ _).add b)
  exact fun s hs => ⟨_,subset_convexHull ℝ _ (mem_range_self (⟨s,hs⟩ : S)),_,hy ⟨s,hs⟩,e ⟨s,hs⟩⟩

theorem FiniteHull.smul {s : ℝ} (f : FiniteHull A) : FiniteHull (s • A) := by
  obtain ⟨S,fin,eq⟩ := f
  exact ⟨s • S,fin.image _,by rw [eq,convexHull_smul]⟩

theorem FiniteHull.pull {T : Set E} (e : E ≃L[ℝ] (ℝ × ℝ)) (h : FiniteHull (e '' T)) :
    FiniteHull T := by
  obtain ⟨S,fin,eq⟩ := h
  refine ⟨e.symm '' S,fin.image _,?_⟩
  have inv : e.symm '' (e '' T) = T := by simp [image_image]
  rw [← inv,eq]
  exact e.symm.toLinearEquiv.toLinearMap.image_convexHull S

local notation "P" => EuclideanSpace ℝ (Fin 2)

private theorem plane_axis {u : P} (hu : u ≠ 0) :
    ∃ μ : P ≃L[ℝ] (ℝ × ℝ), ∀ p, (μ p).1 = ⟪u,p⟫ := by
  let L : P →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (u 0*p 0+u 1*p 1, u 0*p 1-u 1*p 0)
      map_add' := by intro x y; ext <;> simp <;> ring
      map_smul' := by intro b x; ext <;> simp [smul_eq_mul] <;> ring }
  have nz : (u 0)^2 + (u 1)^2 ≠ 0 := by
    intro e
    apply hu
    ext i
    fin_cases i
    · change u 0 = 0
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 1)])
    · change u 1 = 0
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 0)])
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    intro x h
    change (u 0*x 0+u 1*x 1,u 0*x 1-u 1*x 0) = ((0:ℝ),(0:ℝ)) at h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    ext i
    fin_cases i
    · change x 0 = 0
      apply mul_left_cancel₀ nz
      linear_combination u 0*a - u 1*b
    · change x 1 = 0
      apply mul_left_cancel₀ nz
      linear_combination u 1*a + u 0*b
  have dim : finrank ℝ P = finrank ℝ (ℝ × ℝ) := by simp
  let μ := (LinearEquiv.ofBijective L
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩).toContinuousLinearEquiv
  refine ⟨μ,fun p => ?_⟩
  change u 0*p 0+u 1*p 1 = ⟪u,p⟫
  simp only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply]

theorem panel_axis {T : Set P} (body : Body T) (sym : -T = T) {u : P} (hu : u ≠ 0) :
    0 < supportValue T 0 u ∧ ∃ e : P ≃L[ℝ] (ℝ × ℝ),
      (∀ p, (e p).1 = ⟪u,p⟫ / supportValue T 0 u) ∧ Panel (e '' T) := by
  obtain ⟨μ,ev⟩ := plane_axis hu
  obtain ⟨h,_,charts⟩ := support_charts body sym μ
  obtain ⟨pos,att,e,axis,proj⟩ := charts 0
  simp only [Real.cos_zero,Real.sin_zero,one_mul,zero_mul,add_zero,ev] at att axis
  have val : supportValue T 0 u = h 0 := by
    simp only [supportValue,sub_zero]
    exact att.csSup_eq
  rw [val]
  refine ⟨pos,e,axis,body.compact.image e.continuous,
    body.convex.linear_image e.toLinearEquiv.toLinearMap,?_,proj⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨-x,by rw [← sym]; exact neg_mem_neg.mpr hx,map_neg e x⟩

end Matheron.FourRays
