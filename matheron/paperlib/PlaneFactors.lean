import RayExtension
import RegularRays

/-! The two line families extend to the whole complex dual and
factor the actual area transform there. No diagonal-line condition
is left in the definition of the planar irreducibility input. -/
open Set MeasureTheory Matheron.Liu TauCeti
open scoped Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "V" => (X →L[ℝ] ℂ)

def EntireIrreducible (S : Set X) : Prop :=
  ∀ A B : V → ℂ, AnalyticOnNhd ℂ A univ → AnalyticOnNhd ℂ B univ →
    (∀ v, exponentialTransform S v = A v * B v) →
    (∀ v, A v ≠ 0) ∨ ∀ v, B v ≠ 0

theorem from_axes {H : V → ℂ} (an : AnalyticOnNhd ℂ H univ)
    (h : ∀ (x : X) (z : ℂ), H (z • axis x) = 0) (v : V) : H v = 0 := by
  apply norm_le_zero_iff.mp
  apply disk_bound_of_mono (b := fun _ => 0) an monotoneOn_const
  intro u hu t
  obtain ⟨x,_,e⟩ := unit_axis hu
  rw [e,smul_smul,h,norm_zero]

/-- Move a translated factorization back to the centred body. The
first factor is multiplied by a unit and keeps all its zeros. -/
theorem remove_translation {S : Set X} (k : IsCompact S) (t : X) {A B : V → ℂ}
    (aa : AnalyticOnNhd ℂ A univ) (eq : ∀ v, exponentialTransform (S+{t}) v = A v * B v) :
    ∃ D : V → ℂ, AnalyticOnNhd ℂ D univ ∧ (∀ v, exponentialTransform S v = D v * B v) ∧
      ∀ v, A v = 0 → D v = 0 := by
  have undo : (fun y => y-t) '' (S+{t}) = S := by
    ext x
    constructor
    · rintro ⟨_,⟨a,ha,_,rfl,rfl⟩,rfl⟩
      simpa using ha
    intro hx
    exact ⟨x+t,⟨x,hx,t,rfl,rfl⟩,add_sub_cancel_right _ _⟩
  let c (v : V) := Complex.exp (-(v t))
  have ac : AnalyticOnNhd ℂ c univ := ((evalDual t).analyticOnNhd univ).neg.cexp
  have id (v : V) : exponentialTransform S v = c v * A v * B v := by
    have e := Fibre.translate_laplace (C := S+{t}) (k.add isCompact_singleton) v t
    rw [undo] at e
    rw [mul_assoc,← eq]
    exact e
  exact ⟨_,ac.mul aa,id,fun v hit => mul_eq_zero_of_right _ hit⟩

theorem EntireIrreducible.translate {S : Set X} (irr : EntireIrreducible S)
    (k : IsCompact S) (t : X) : EntireIrreducible (S + {t}) := by
  intro A B aa ab eq
  obtain ⟨D,ad,prod,sub⟩ := remove_translation k t aa eq
  rcases irr D B ad ab prod with h|h
  · exact Or.inl fun v hit => h v (sub v hit)
  exact Or.inr h

/-- Put the normalization constant in the first factor so the second
factor agrees exactly with its prescribed values. -/
theorem RayFamily.product_right {S : Set X} (body : Body S)
    {m : ℕ → ℕ} {C T : Set X} {F G : X → ℂ → ℂ}
    (a : RayFamily m C F) (b : RayFamily m T G)
    (prod : ∀ w z, F w z * G w z / (F w 0 * G w 0) = Liu.ray S (axis w) z) :
    ∃ A B : V → ℂ, AnalyticOnNhd ℂ A univ ∧ AnalyticOnNhd ℂ B univ ∧
      (∀ v, exponentialTransform S v = A v * B v) ∧
      (∀ w z, F w z = 0 → A (z • axis w) = 0) ∧
      (∀ w z, B (z • axis w) = G w z) := by
  obtain ⟨A,aa,fa⟩ := a.germ.extend a.joint a.entire
  obtain ⟨B,ab,fb⟩ := b.germ.extend b.joint b.entire
  have zero (u : V) : (0:ℂ) • u = 0 := zero_smul ℂ u
  let c : ℂ := (volume.real S : ℂ) / (A 0 * B 0)
  have ac : AnalyticOnNhd ℂ (fun v => c * A v) univ :=
    fun v hv => analyticAt_const.mul (aa v hv)
  have eq (v : V) : exponentialTransform S v = c * A v * B v := by
    refine sub_eq_zero.mp (from_axes ((transform_entire body).sub (ac.mul ab)) ?_ v)
    intro w z
    apply sub_eq_zero.mpr
    change exponentialTransform S (z • axis w) = c * A (z • axis w) * B (z • axis w)
    have h := prod w z
    rw [← fa,← fb,← fa,← fb,zero,Liu.ray] at h
    have pos := Complex.ofReal_ne_zero.mpr (vol_pos body).ne'
    calc
      _ = (volume.real S : ℂ) * (A (z • axis w) * B (z • axis w) / (A 0 * B 0)) := by
        rw [h,mul_inv_cancel_left₀ pos]
      _ = _ := by unfold c; ring
  exact ⟨_,_,ac,ab,eq,fun w z hit => by rw [fa,hit,mul_zero],fb⟩

/-- The extension preserves the physical zeros of each named factor. -/
theorem RayFamily.entire_product {S : Set X} (body : Body S)
    {m : ℕ → ℕ} {C T : Set X} {F G : X → ℂ → ℂ}
    (a : RayFamily m C F) (b : RayFamily m T G)
    (prod : ∀ w z, F w z * G w z / (F w 0 * G w 0) = Liu.ray S (axis w) z) :
    ∃ A B : V → ℂ, AnalyticOnNhd ℂ A univ ∧ AnalyticOnNhd ℂ B univ ∧
      (∀ v, exponentialTransform S v = A v * B v) ∧
      (∀ w z, F w z = 0 → A (z • axis w) = 0) ∧
      (∀ w z, G w z = 0 → B (z • axis w) = 0) := by
  obtain ⟨A,B,aa,ab,eq,left,right⟩ := a.product_right body b prod
  exact ⟨A,B,aa,ab,eq,left,fun w z hit => (right w z).trans hit⟩

theorem EntireIrreducible.rays {S : Set X} (irr : EntireIrreducible S) (body : Body S)
    {m : ℕ → ℕ} {C T : Set X} {F G : X → ℂ → ℂ}
    (a : RayFamily m C F) (b : RayFamily m T G)
    (prod : ∀ w z, F w z * G w z / (F w 0 * G w 0) = Liu.ray S (axis w) z) :
    (∀ w z, F w z ≠ 0) ∨ ∀ w z, G w z ≠ 0 := by
  obtain ⟨A,B,aa,ab,eq,left,right⟩ := a.entire_product body b prod
  exact (irr A B aa ab eq).imp
    (fun h w z hit => h _ (left w z hit)) (fun h w z hit => h _ (right w z hit))

end Matheron.DoubleTilt
