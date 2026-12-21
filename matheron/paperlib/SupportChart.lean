import Contact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

/-! Continuous support values and normalized projection coordinates. -/
open Set Real
open scoped Pointwise
noncomputable section
namespace Matheron.FourRays

def projectionChart (t a : ℝ) (ha : a ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => ((cos t*p.1+sin t*p.2)/a, cos t*p.2-sin t*p.1)
      map_add' := by intro x y; ext <;> simp <;> ring
      map_smul' := by intro b x; ext <;> simp [smul_eq_mul] <;> ring }
  have i : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    rintro ⟨x,y⟩ h
    change ((cos t*x+sin t*y)/a, cos t*y-sin t*x) = ((0:ℝ), (0:ℝ)) at h
    obtain ⟨hx,hy⟩ := Prod.mk.inj h
    have ex := (div_eq_zero_iff.mp hx).resolve_right ha
    apply Prod.ext
    · change x = 0
      linear_combination cos t*ex - sin t*hy - x*(sin_sq_add_cos_sq t)
    · change y = 0
      linear_combination sin t*ex + cos t*hy - y*(sin_sq_add_cos_sq t)
  exact (LinearEquiv.ofInjectiveEndo L i).toContinuousLinearEquiv

theorem support_charts {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Set E} (hT : Body T) (sym : -T = T) (μ : E ≃L[ℝ] (ℝ × ℝ)) :
    ∃ h : ℝ → ℝ, Continuous h ∧ ∀ t, 0 < h t ∧
      IsGreatest ((fun p => cos t*(μ p).1 + sin t*(μ p).2) '' T) (h t) ∧ ∃ e : E ≃L[ℝ] (ℝ × ℝ),
      (∀ p, (e p).1 = (cos t*(μ p).1 + sin t*(μ p).2)/h t) ∧
        Prod.fst '' (e '' T) = Icc (-1) 1 := by
  let u (t : ℝ) (p : E) := cos t*(μ p).1 + sin t*(μ p).2
  let h (t) := sSup (u t '' T)
  refine ⟨h,hT.compact.continuous_sSup (f := u) (by
    change Continuous (fun p : ℝ × E => u p.1 p.2)
    unfold u
    fun_prop),?_⟩
  intro t
  let A := μ.trans (projectionChart t 1 one_ne_zero)
  have oa : IsOpenMap (u t) := by
    have e : Prod.fst ∘ A = u t := by
      funext p
      change u t p / 1 = u t p
      exact div_one _
    rw [← e]
    exact isOpenMap_fst.comp A.isOpenMap
  have op (p : E) (hp : p ∈ T) : -p ∈ T := by rw [← sym]; exact neg_mem_neg.mpr hp
  have odd (p : E) : u t (-p) = -u t p := by simp [u]; ring
  obtain ⟨x,hx,eq,le⟩ := hT.compact.exists_sSup_image_eq_and_ge (hT.full.mono interior_subset)
    (show Continuous (u t) by unfold u; fun_prop).continuousOn
  change h t = u t x at eq
  have bd (p) (hp : p ∈ T) : u t p ∈ Icc (-h t) (h t) := by
    have b := le _ (op p hp)
    rw [odd] at b
    rw [eq]
    exact ⟨neg_le.mp b,le p hp⟩
  have pos : 0 < h t := by
    have sub : u t '' T ⊆ Icc (-h t) (h t) := by rintro _ ⟨p,hp,rfl⟩; exact bd p hp
    have ne := ((hT.full.image (u t)).mono (oa.image_interior_subset T)).mono (interior_mono sub)
    rw [interior_Icc] at ne
    obtain ⟨y,hy,hz⟩ := ne
    linarith
  let e := μ.trans (projectionChart t (h t) pos.ne')
  have ev (p : E) : (e p).1 = u t p / h t := rfl
  refine ⟨pos,⟨⟨x,hx,eq.symm⟩,?_⟩,e,ev,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (bd p hp).2
  rw [image_image]
  have c := hT.convex.isPreconnected.image (fun p => (e p).1)
    (continuous_fst.comp e.continuous).continuousOn
  have hi : (1:ℝ) ∈ (fun p => (e p).1) '' T := ⟨x,hx,by dsimp only; rw [ev,← eq,div_self pos.ne']⟩
  have lo : (-1:ℝ) ∈ (fun p => (e p).1) '' T := ⟨-x,op x hx,by dsimp only; rw [ev,odd,neg_div,← eq,div_self pos.ne']⟩
  refine Subset.antisymm ?_ (c.ordConnected.out lo hi)
  rintro _ ⟨p,hp,rfl⟩
  change (e p).1 ∈ Icc (-1:ℝ) 1
  rw [ev]
  exact ⟨(le_div_iff₀ pos).mpr (by simpa using (bd p hp).1),
    (div_le_iff₀ pos).mpr (by simpa using (bd p hp).2)⟩

end Matheron.FourRays
