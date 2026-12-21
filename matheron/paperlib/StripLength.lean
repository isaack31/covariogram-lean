import ArcCoordinates
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Compare the length of a set of contacts with its tangential projection.
Endpoint faces need not have zero length. Only the open strip is used. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem length_from_projection {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Nonempty X] {S : Set X} {f : X → ℝ} {a b : ℝ} (ab : a ≤ b)
    (lo : Ioo a b ⊆ f '' S) (hi : f '' S ⊆ Icc a b)
    (bi : ∀ y ∈ S, ∀ z ∈ S, dist (f y) (f z) ≤ 2 * dist y z ∧
      dist y z ≤ 2 * dist (f y) (f z)) :
    (μH[1] S).toReal / 2 ≤ b-a ∧ b-a ≤ 2 * (μH[1] S).toReal := by
  have inj : InjOn f S := by
    intro y hy z hz eq
    have h := (bi y hy z hz).2
    rw [eq,dist_self,mul_zero] at h
    exact dist_le_zero.mp h
  have hf : LipschitzOnWith 2 f S :=
    LipschitzOnWith.of_dist_le_mul fun y hy z hz => by simpa using (bi y hy z hz).1
  have hg : LipschitzOnWith 2 (Function.invFunOn f S) (f '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [inj.leftInvOn_invFunOn hy,inj.leftInvOn_invFunOn hz]
    simpa using (bi y hy z hz).2
  have len : μH[1] (f '' S) = ENNReal.ofReal (b-a) := by
    rw [hausdorffMeasure_real]
    exact le_antisymm ((measure_mono hi).trans_eq Real.volume_Icc)
      (Real.volume_Ioo.symm.trans_le (measure_mono lo))
  have small := hg.hausdorffMeasure_image_le (d := 1) zero_le_one
  have large := hf.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [inj.leftInvOn_invFunOn.image_image,len] at small
  rw [len] at large
  norm_num [ENNReal.rpow_one] at small large
  have fin : (2 : ℝ≥0∞) * ENNReal.ofReal (b-a) ≠ ⊤ := by finiteness
  have sfin := ne_top_of_le_ne_top fin small
  have l := ENNReal.toReal_mono fin small
  have u := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) sfin) large
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr ab)] at l u
  exact ⟨by linarith,by linarith⟩

namespace ArcChart

private theorem compare_dist {x d q D m : ℝ} (hd : |d| ≤ m * |x|)
    (small : m ≤ 1) (shear : |q| * m ≤ 1/2)
    (pos : 0 ≤ D) (sq : D^2 = (x-q*d)^2 + d^2) :
    |x| ≤ 2 * D ∧ D ≤ 2 * |x| := by
  have h : |q*d| ≤ |x|/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hd (abs_nonneg q)).trans
      (by rw [← mul_assoc]; linarith [mul_le_mul_of_nonneg_right shear (abs_nonneg x)])
  have h₁ : |x-q*d| ≤ D := by
    apply (sq_le_sq₀ (abs_nonneg _) pos).mp
    rw [sq_abs]
    linarith [sq_nonneg d]
  have h₂ : |x-q*d| ≤ 3/2*|x| := (abs_sub _ _).trans (by linarith)
  have h₃ : |d| ≤ |x| := hd.trans (mul_le_of_le_one_left (abs_nonneg x) small)
  constructor
  · have t := abs_add_le (x-q*d) (q*d)
    rw [sub_add_cancel] at t
    linarith
  · apply (sq_le_sq₀ pos (by positivity)).mp
    have e := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    have w := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
    rw [sq_abs] at e w
    nlinarith only [sq,e,w,sq_nonneg |x|]

variable (A : ArcChart) {K : Set E} {s t a b : ℝ}

theorem strip_dist (small : max (-s) t ≤ 1) (shear : |A.q| * max (-s) t ≤ 1/2)
    (y : E) (hy : y ∈ A.strip K s t) (z : E) (hz : z ∈ A.strip K s t) :
    dist (A.abscissa y) (A.abscissa z) ≤ 2 * dist y z ∧
      dist y z ≤ 2 * dist (A.abscissa y) (A.abscissa z) := by
  rw [Real.dist_eq]
  refine compare_dist ?_ small shear dist_nonneg (A.dist_sq y z)
  obtain ⟨iy,u,hu,sup⟩ := hy
  obtain ⟨iz,v,hv,sup'⟩ := hz
  have bound (w : ℝ) (hw : w ∈ Ioo s t) :
      |w*(A.abscissa y-A.abscissa z)| ≤ max (-s) t * |A.abscissa y-A.abscissa z| := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [hw.1,le_max_left (-s) t],hw.2.le.trans (le_max_right _ _)⟩
  exact abs_le.mpr ⟨by linarith only [sup' y iy,(abs_le.mp (bound v hv)).1],
    by linarith only [sup z iz,(abs_le.mp (bound u hu)).2]⟩

theorem strip_length (k : IsCompact K) (cv : Convex ℝ K) (lt : s < t)
    (l : SupportsAt (A.coords '' K) a s) (r : SupportsAt (A.coords '' K) b t)
    (left : ∀ w, SupportsAt (A.coords '' K) w s → w ≤ a)
    (right : ∀ w, SupportsAt (A.coords '' K) w t → b ≤ w)
    (small : max (-s) t ≤ 1) (shear : |A.q| * max (-s) t ≤ 1/2) :
    (μH[1] (A.strip K s t)).toReal / 2 ≤ b-a ∧ b-a ≤ 2 * (μH[1] (A.strip K s t)).toReal := by
  obtain ⟨lo,hi⟩ := A.strip_interval k cv l r left right
  exact length_from_projection (le_of_not_gt fun h => lt.not_ge (r.ordered l h))
    lo hi (A.strip_dist small shear)

end ArcChart
end Matheron.Contact
