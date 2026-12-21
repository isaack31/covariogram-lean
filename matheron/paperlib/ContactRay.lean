import JointRatio
import TranslateRank

/-! The leading coefficients of the actual contact rows factor the
normalized transform on the entire complex transverse line. -/
open Set MeasureTheory Filter Matheron.Boundary Matheron.Liu
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Coords" => ((X × X) × X)
variable {I J : Set (X × X)} {u v : X} {A B : Set X}
    {K : Set E} {φ : E ≃L[ℝ] Coords} {p q : E}
    {a b : BaseContact K} {P Q : ℂ → Polynomial ℂ} {d e : ℕ}
    {f g : (E →L[ℝ] ℂ) → ℂ}

private theorem agree {F G : ℂ → ℂ} (hf : Differentiable ℂ F) (hg : Differentiable ℂ G)
    (eq : ∀ t : ℝ, F t = G t) : ∀ z, F z = G z := by
  intro z
  exact sub_eq_zero.mp (extend_zeros (a := id)
    (by simpa using (Set.not_countable_univ (α := ℝ)))
    (hf.sub hg) (fun t => sub_eq_zero.mpr (eq t)) z)

private theorem plane_axis (T : Set X) (w : X) (t : ℝ) :
    Liu.ray T (axis w) t = (↑(laplace T (t • w) / laplace T 0) : ℂ) := by
  rw [Liu.ray,axis_scale,real_normalizer,show laplace T 0 = volume.real T by simp [laplace],
    Complex.ofReal_div,div_eq_inv_mul]

theorem contact_ray (hK : Body K) (k : IsCompact I) (l : IsCompact J)
    (ci : Convex ℝ I) (cj : Convex ℝ J) (di : Body (base I)) (dj : Body (base J))
    (chart : Chart K I J φ (p+q)) (la : Tracks I u A) (lb : Tracks J v B)
    (full : Body (A+B)) (w : X)
    (ea : a.axis = axis (first φ u)) (eb : b.axis = axis (second φ v))
    (row : TiltRow K f g p q b.axis a.axis d e (axis (vertical φ w)) (fibreRatio K a.frame a.x) P)
    (other : TiltRow K g f q p a.axis b.axis e d (axis (vertical φ w)) (fibreRatio K b.frame b.x) Q)
    (ag : Along (recentered g q) a.axis e)
    (np : (P 0).coeff d ≠ 0) (nq : (Q 0).coeff e ≠ 0) :
    ∀ z : ℂ, (P z).coeff d * (Q z).coeff e / ((P 0).coeff d * (Q 0).coeff e) =
      Liu.ray (A+B) (axis w) z := by
  refine agree (((row.analytic d).mul (other.analytic e)).div_const _)
    (ray_valid full _).entire ?_
  intro t
  have iter := successive_product hK row other ag np nq (t:ℂ)
  rw [ea,eb,axis_scale,← map_smul] at iter
  have inst : NeBot successive := by
    refine ⟨fun h => ?_⟩
    have e : ∀ᶠ _ : ℝ in atTop, ∀ᶠ _ : ℝ in atTop, False :=
      (show ∀ᶠ _ in successive, False by rw [h]; simp)
    exact e.exists.choose_spec.exists.choose_spec
  rw [plane_axis]
  exact tendsto_nhds_unique iter (joint_ratio hK k l ci cj di dj chart la lb full (t • w))

end Matheron.DoubleTilt
