import SupportedPhase
import HalfLevels
import Mathlib.Analysis.Convex.Continuous

/-! Half-lengths of closed tilted sublevels. A supporting line of
arbitrary steeper slope bounds each ray, even on an unbounded domain. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
open MeasureTheory Real Jumps

namespace SupportedPhase
variable (p : SupportedPhase) {t σ x y r s : ℝ}

def ClosedCuts : Prop :=
  ∀ t r : ℝ, IsClosed {u | u ∈ p.domain ∧ p.φ u - t*u ≤ r}

def centered (t x : ℝ) := p.φ (p.atSlope t + x) - p.φ (p.atSlope t) - t*x

def ray (t σ r : ℝ) : Set ℝ :=
  {u | 0 ≤ u ∧ p.atSlope t + σ*u ∈ p.domain ∧ p.centered t (σ*u) ≤ r}

def reach (t σ r : ℝ) := sSup (p.ray t σ (max 0 r))

theorem zero_mem (t σ : ℝ) (hr : 0 ≤ r) : 0 ∈ p.ray t σ r := by
  simp [ray,centered,p.mem,hr]

theorem closed_ray (cl : p.ClosedCuts) (t σ r : ℝ) : IsClosed (p.ray t σ r) := by
  have eq : p.ray t σ r = Ici 0 ∩ (fun u => p.atSlope t + σ*u) ⁻¹'
      {x | x ∈ p.domain ∧ p.φ x - t*x ≤ r + p.φ (p.atSlope t) - t*p.atSlope t} := by
    ext x
    simp only [ray,centered,mem_ofPred_eq,mem_inter_iff,mem_Ici,mem_preimage]
    exact and_congr_right fun _ => and_congr_right fun _ => by constructor <;> intro <;> linarith
  rw [eq]
  exact isClosed_Ici.inter ((cl t _).preimage (by fun_prop))

theorem ray_bound (sg : |σ| = 1) (t M : ℝ) :
    ∃ C : ℝ, ∀ {r u : ℝ}, u ∈ p.ray t σ r → M*u ≤ r+C := by
  let z := t+σ*M
  refine ⟨p.φ (p.atSlope t) - p.φ (p.atSlope z) - z*(p.atSlope t-p.atSlope z),?_⟩
  intro r u hu
  obtain ⟨_,mem,level⟩ := hu
  have sup := p.support z _ mem
  unfold centered at level
  unfold z at sup ⊢
  have e : σ ^ 2 = 1 := by rw [← sq_abs,sg,one_pow]
  linarith only [sup,level,congrArg (· * (M*u)) e]

theorem greatest (cl : p.ClosedCuts) (sg : |σ| = 1) (t r : ℝ) :
    IsGreatest (p.ray t σ (max 0 r)) (p.reach t σ r) := by
  obtain ⟨C,h⟩ := p.ray_bound sg t 1
  apply (p.closed_ray cl _ _ _).isGreatest_csSup ⟨0,p.zero_mem _ _ (le_max_left _ _)⟩
  exact ⟨max 0 r + C,fun _ hu => by simpa using h hu⟩

theorem reach_mem (cl : p.ClosedCuts) (sg : |σ| = 1) (t : ℝ) (hr : 0 ≤ r) :
    p.reach t σ r ∈ p.ray t σ r := by
  have h := (p.greatest cl sg t r).1
  rwa [max_eq_right hr] at h

theorem ray_combo {a b : ℝ} (hx : x ∈ p.ray t σ r) (hy : y ∈ p.ray t σ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a+b=1) :
    a*x+b*y ∈ p.ray t σ (a*r+b*s) := by
  obtain ⟨nx,mx,hx⟩ := hx
  obtain ⟨ny,my,hy⟩ := hy
  have eq : p.atSlope t + σ*(a*x+b*y) = a*(p.atSlope t+σ*x)+b*(p.atSlope t+σ*y) := by
    linarith only [congrArg (· * p.atSlope t) ab]
  have z := p.convex.2 mx my ha hb ab
  simp only [smul_eq_mul, ← eq] at z
  refine ⟨add_nonneg (mul_nonneg ha nx) (mul_nonneg hb ny),?_,?_⟩
  · rw [eq]
    exact p.convex.1 mx my ha hb ab
  · unfold centered at hx hy ⊢
    linarith only [z,mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
      congrArg (· * p.φ (p.atSlope t)) ab]

theorem reach_iff (cl : p.ClosedCuts) (sg : |σ| = 1) (t : ℝ)
    (hr : 0 ≤ r) (hx : 0 ≤ x) : x ≤ p.reach t σ r ↔ x ∈ p.ray t σ r := by
  constructor
  · intro h
    rcases (hx.trans h).eq_or_lt with hz|pos
    · have e := le_antisymm (h.trans hz.ge) hx
      rw [e]
      exact p.zero_mem _ _ hr
    have H := p.ray_combo (p.zero_mem t σ hr) (p.reach_mem cl sg t hr)
      (sub_nonneg.mpr ((div_le_one pos).mpr h)) (div_nonneg hx pos.le) (sub_add_cancel _ _)
    rwa [mul_zero,zero_add,div_mul_cancel₀ _ pos.ne',← add_mul,sub_add_cancel,one_mul] at H
  · intro h
    apply (p.greatest cl sg t r).2
    rwa [max_eq_right hr]

theorem reach_mono (cl : p.ClosedCuts) (sg : |σ| = 1) (t : ℝ) : Monotone (p.reach t σ) := by
  intro a b h
  obtain ⟨nn,m,v⟩ := (p.greatest cl sg t a).1
  exact (p.greatest cl sg t b).2 ⟨nn,m,v.trans (max_le_max le_rfl h)⟩

theorem reach_concave (cl : p.ClosedCuts) (sg : |σ| = 1) (t : ℝ) :
    ConcaveOn ℝ (Ici 0) (p.reach t σ) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb e
  have h := p.ray_combo (p.reach_mem cl sg t (mem_Ici.mp hx))
    (p.reach_mem cl sg t (mem_Ici.mp hy)) ha hb e
  exact (p.reach_iff cl sg t (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)) h.1).mpr h

end SupportedPhase

end Matheron.Contact
