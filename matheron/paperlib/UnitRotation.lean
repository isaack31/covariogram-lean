import RayRotation
import TauCeti.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Separation.Connected

/-! Uniform rotation on the whole support sphere. Small normalized
chords supply the arcs. Preconnectedness propagates boundedness and
compactness gives a single bound, also for the opposite directions. -/
open Set Metric Filter
open scoped Topology
noncomputable section
namespace Matheron.DoubleTilt

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {h : Seminorm ℝ E} {Λ : Set E} {F : E → ℂ → ℂ} {x y : E}

structure PhaseSphere (h : Seminorm ℝ E) (Λ : Set E) (F : E → ℂ → ℂ) : Prop where
  positive : ∀ x, x ≠ 0 → 0 < h x
  gap : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → 2 ≤ h (x-y)
  phase : ∀ x, h x = 1 → ∀ n : ℕ, F x n = 0 → (n:ℝ) • x ∈ Λ
  zeros : ∀ x, h x = 1 → RealZeros (F x)
  cont : Continuous (Function.uncurry F)

namespace PhaseSphere

theorem unit_sphere (positive : ∀ x, x ≠ 0 → 0 < h x) (dim : 1 < Module.rank ℝ E) :
    IsCompact {x | h x = 1} ∧ IsPreconnected {x | h x = 1} := by
  let f (z : E) := (h z)⁻¹ • z
  have pos (z : E) (hz : z ∈ sphere (0:E) 1) : 0 < h z :=
    positive z (by rintro rfl; simp at hz)
  have hc : ContinuousOn f (sphere (0:E) 1) :=
    (h.continuous_of_finiteDimensional.continuousOn.inv₀
      (fun z hz => (pos z hz).ne')).smul continuousOn_id
  have eq : {x | h x = 1} = f '' sphere (0:E) 1 := by
    ext z
    constructor
    · intro hz
      change h z = 1 at hz
      have ne : z ≠ 0 := by rintro rfl; simp at hz
      refine ⟨‖z‖⁻¹ • z,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm ne),?_⟩
      simp only [f,map_smul_eq_mul,hz,Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖⁻¹),
        mul_one,inv_inv,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr ne),one_smul]
    rintro ⟨w,hw,rfl⟩
    change h ((h w)⁻¹ • w) = 1
    rw [map_smul_eq_mul,Real.norm_of_nonneg (inv_nonneg.mpr (pos w hw).le),
      inv_mul_cancel₀ (pos w hw).ne']
  rw [eq]
  exact ⟨(isCompact_sphere _ _).image_of_continuousOn hc,
    (isConnected_sphere dim (0:E) zero_le_one).isPreconnected.image f hc⟩

private theorem chord (data : PhaseSphere h Λ F) (hx : h x = 1) (hy : h y = 1)
    (close : h (y-x) < 1/4) :
    ∃ v : ℝ → E, v 0 = x ∧ v 1 = y ∧ RayArc h Λ v (fun t => F (v t)) := by
  let u (t : ℝ) := min (max t 0) 1
  let p (t : ℝ) := x + u t • (y-x)
  let v (t : ℝ) := (h (p t))⁻¹ • p t
  have lip : LipschitzWith 1 u := (LipschitzWith.id.max_const 0).min_const 1
  have cp : Continuous p := continuous_const.add (lip.continuous.smul continuous_const)
  have lower (t : ℝ) : 1/2 < h (p t) := by
    have d := abs_sub_map_le_sub h (p t) x
    have a : 0 ≤ u t := le_min (le_max_right _ _) zero_le_one
    have b : u t ≤ 1 := min_le_right _ _
    have rel : p t - x = u t • (y-x) := add_sub_cancel_left _ _
    rw [rel,map_smul_eq_mul,Real.norm_of_nonneg a,hx,abs_le] at d
    nlinarith [apply_nonneg h (y-x)]
  have pos (t : ℝ) : 0 < h (p t) := lt_trans (by norm_num) (lower t)
  have cv : Continuous v :=
    ((h.continuous_of_finiteDimensional.comp cp).inv₀ (fun t => (pos t).ne')).smul cp
  have unit (t : ℝ) : h (v t) = 1 := by
    unfold v
    rw [map_smul_eq_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr (pos t).le),inv_mul_cancel₀ (pos t).ne']
  refine ⟨v,by simp [v,p,u,hx],by simp [v,p,u,hy],unit,?_,data.gap,
    fun t => data.phase _ (unit t),fun t => data.zeros _ (unit t),
    data.cont.comp ((cv.comp continuous_fst).prodMk continuous_snd)⟩
  intro s t
  have dist : h (p s-p t) ≤ |s-t| * (1/4) := by
    rw [show p s-p t = (u s-u t) • (y-x) by simp [p,sub_smul],
      map_smul_eq_mul,Real.norm_eq_abs]
    have l : |u s-u t| ≤ |s-t| := by simpa [Real.dist_eq] using lip.dist_le_mul s t
    exact mul_le_mul l close.le (apply_nonneg _ _) (abs_nonneg _)
  have scale (r : ℝ) : h (p r) • v r = p r := smul_inv_smul₀ (pos r).ne' _
  have id : h (p s) • (v s-v t) = (p s-p t) - (h (p s)-h (p t)) • v t := by
    rw [smul_sub,sub_smul,scale,scale]
    abel
  have bd := map_sub_le_add h (p s-p t) ((h (p s)-h (p t)) • v t)
  rw [← id,map_smul_eq_mul,map_smul_eq_mul,unit,Real.norm_of_nonneg (pos s).le,
    Real.norm_eq_abs,mul_one] at bd
  apply le_of_mul_le_mul_left _ (pos s)
  nlinarith [abs_sub_map_le_sub h (p s) (p t),mul_le_mul_of_nonneg_right (lower s).le (abs_nonneg (s-t))]

private def Cut (F : E → ℂ → ℂ) (x : E) (n : ℕ) :=
  0 < n ∧ ∀ z, F x z = 0 → z.re < n

private theorem nearby (h : Seminorm ℝ E) (x : E) :
    ∀ᶠ y in 𝓝[{x | h x = 1}] x, h (y-x) < 1/4 ∧ h y = 1 := by
  have small : ∀ᶠ y in 𝓝 x, h (y-x) < 1/4 :=
    (h.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)).continuousAt
      (gt_mem_nhds (show h (x-x) < 1/4 by simp))
  exact (small.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin

private theorem extend (data : PhaseSphere h Λ F) (hx : h x = 1) (hy : h y = 1)
    (close : h (y-x) < 1/4) {n : ℕ} (initial : Cut F x n) : Cut F y (2^4*n) := by
  obtain ⟨v,vx,vy,arc⟩ := data.chord hx hy close
  rw [← vx] at initial
  rw [← vy]
  exact ⟨Nat.mul_pos (by decide) initial.1,
    arc.uniform initial.1 initial.2 4 (show |(1:ℝ)-0| ≤ (↑(4:ℕ):ℝ)/4 by norm_num)⟩

/-- Bounded positive zeros in one direction imply a uniform upper
bound in all directions. Neither the factor nor its zeros need be even. -/
theorem uniform (data : PhaseSphere h Λ F) (dim : 1 < Module.rank ℝ E)
    (hx : h x = 1) {n : ℕ} (pn : 0 < n) (initial : ∀ z, F x z = 0 → z.re < n) :
    ∃ N : ℕ, ∀ y, h y = 1 → ∀ z, F y z = 0 → z.re < N := by
  obtain ⟨compact,con⟩ := unit_sphere data.positive dim
  have local_step (a : E) (ha : h a = 1) :
      ∀ᶠ b in 𝓝[{x | h x = 1}] a, ((∃ k, Cut F a k) ↔ ∃ k, Cut F b k) := by
    filter_upwards [nearby h a] with b small
    have rev : h (a-b) < 1/4 := by rw [← neg_sub b a,map_neg_eq_map]; exact small.1
    exact ⟨fun ⟨_,u⟩ => ⟨_,data.extend ha small.2 small.1 u⟩,
      fun ⟨_,u⟩ => ⟨_,data.extend small.2 ha rev u⟩⟩
  have all (y : E) (hy : h y = 1) : ∃ k, Cut F y k :=
    (con.induction₂ (fun a b => (∃ k, Cut F a k) ↔ ∃ k, Cut F b k) local_step
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy).mp ⟨n,pn,initial⟩
  refine compact.induction_on (p := fun s => ∃ k : ℕ, ∀ y ∈ s, ∀ z, F y z = 0 → z.re < k)
    ⟨0,fun _ e => e.elim⟩ (fun _ _ sub ⟨k,hk⟩ => ⟨k,fun y hy => hk _ (sub hy)⟩) ?_ ?_
  · rintro _ _ ⟨k,hk⟩ ⟨l,hl⟩
    refine ⟨max k l,?_⟩
    rintro y (hy|hy) z hz
    · exact (hk y hy z hz).trans_le (Nat.cast_le.mpr (le_max_left _ _))
    exact (hl y hy z hz).trans_le (Nat.cast_le.mpr (le_max_right _ _))
  intro y hy
  obtain ⟨k,hk⟩ := all y hy
  exact ⟨_,nearby h y,2^4*k,fun w hw => (data.extend hy hw.2 hw.1 hk).2⟩

end PhaseSphere
end Matheron.DoubleTilt
