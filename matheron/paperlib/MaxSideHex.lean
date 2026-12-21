import MaxSideWitness

/-! The integral case. Vertex heights can only be -1, 0, or 1. The
extra contact at (2,0) determines the two ends of the middle row. -/
open Set Module Matheron.Liu Matheron.FourRays
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt.Turn.MaxSide

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "P" => ℝ × ℝ
local notation "Form" => X →ₗ[ℝ] ℝ
variable {S V : Set X} {p q : X}


variable {e : X ≃L[ℝ] P} {u v r : X}

private theorem convex_hex : Convex ℝ hex := by
  rintro ⟨x,y⟩ ⟨h₁,h₂⟩ ⟨z,w⟩ ⟨k₁,k₂⟩ a b ha hb total
  change |y| ≤ 1 at h₁
  change |x| + |y| ≤ 2 at h₂
  change |w| ≤ 1 at k₁
  change |z| + |w| ≤ 2 at k₂
  have tri (s t : ℝ) : |a*s + b*t| ≤ a*|s| + b*|t| := by
    simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*s) (b*t)
  change |a*y + b*w| ≤ 1 ∧ |a*x + b*z| + |a*y + b*w| ≤ 2
  constructor
  · linarith only [tri y w,total,mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left k₁ hb]
  linarith only [tri x z,tri y w,total,mul_le_mul_of_nonneg_left h₂ ha,mul_le_mul_of_nonneg_left k₂ hb]

private theorem fills_hex {D : Set P} (d : Convex ℝ D)
    (opp : ∀ z ∈ D, -z ∈ D) (top : ∀ x : ℝ, |x| ≤ 1 → (x,1) ∈ D)
    (right : (2,0) ∈ D) : hex ⊆ D := by
  have left : ((-2:ℝ),0) ∈ D := by simpa using opp _ right
  have half (x y : ℝ) (hy : 0 ≤ y) (le : y ≤ 1) (sum : |x|+y ≤ 2) : (x,y) ∈ D := by
    let a := x / (2-y)
    have pos : 0 < 2-y := by linarith
    have unit : |a| ≤ 1 := by
      rw [show a = x / (2-y) by rfl,abs_div,abs_of_pos pos]
      exact (div_le_iff₀ pos).mpr (by linarith)
    have mid : (2*a,0) ∈ D := by
      apply horizontal d (by norm_num : (0:ℝ) < 2) left right
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith
    have mix := d (top a unit) mid hy (sub_nonneg.mpr le) (by linarith)
    have eq : y • (a,(1:ℝ)) + (1-y) • (2*a,(0:ℝ)) = (x,y) := by
      ext <;> simp [smul_eq_mul]
      have id : a * (2-y) = x := div_mul_cancel₀ _ pos.ne'
      linarith
    rwa [eq] at mix
  rintro ⟨x,y⟩ ⟨bd,sum⟩
  change |y| ≤ 1 at bd
  change |x| + |y| ≤ 2 at sum
  rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hy] at bd sum
    exact half x y hy bd sum
  rw [abs_of_nonpos hy] at bd sum
  have mem := half (-x) (-y) (neg_nonneg.mpr hy) bd (by rwa [abs_neg])
  simpa using opp _ mem

theorem Hit.hexagon (hit : Hit S V e r) (body : Body S)
    (hull : S = convexHull ℝ V) (sym : -S = S) (f : SideFrame S e u v)
    (integral : ∀ z ∈ V, ∃ i j : ℤ, (e z).1 = (i:ℝ) ∧ (e z).2 = (j:ℝ)) :
    e '' S = hex := by
  have sub : V ⊆ S := hull.symm ▸ subset_convexHull ℝ V
  have opp : ∀ z ∈ e '' S, -z ∈ e '' S := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨-z,opposite sym hz,map_neg e z⟩
  obtain ⟨i,j,xi,yj⟩ := integral r hit.mem
  have xr : (e r).1 = 2 := by
    have lo : (1:ℝ) < (i:ℝ) := hit.wide.trans_eq xi
    have hi : (i:ℝ) < 3 := xi.symm.trans_lt hit.narrow
    have a : (1:ℤ) < i := by exact_mod_cast lo
    have b : i < (3:ℤ) := by exact_mod_cast hi
    rw [xi,show i = 2 by omega]
    norm_num
  have yr : (e r).2 = 0 := by
    have lo : (0:ℝ) ≤ (j:ℝ) := by linarith [hit.low]
    have hi : (j:ℝ) < 1 := yj.symm.trans_lt hit.high
    have a : (0:ℤ) ≤ j := by exact_mod_cast lo
    have b : j < (1:ℤ) := by exact_mod_cast hi
    rw [yj,show j = 0 by omega,Int.cast_zero]
  have side := hit.tilt xr yr
  have middle (z : X) (hz : z ∈ S) (h : (e z).2 = 0) : |(e z).1| ≤ 2 := by
    have lo := side _ (opposite sym hz)
    rw [map_neg,Prod.fst_neg,Prod.snd_neg,h] at lo
    exact abs_le.mpr ⟨by linarith,by linarith [side z hz]⟩
  have upper_row (z : P) (hz : z ∈ e '' S) (h : z.2 = 1) : |z.1| ≤ 1 := by
    apply (f.top z.1).mp
    rwa [← h,Prod.mk.eta]
  have incl : e '' V ⊆ hex := by
    rintro _ ⟨z,hz,rfl⟩
    have mem : e z ∈ e '' S := ⟨z,sub hz,rfl⟩
    have bd := f.bound _ mem
    refine ⟨bd,?_⟩
    obtain ⟨_,k,_,yk⟩ := integral z hz
    have small : |k| ≤ (1:ℤ) := by rw [yk] at bd; exact_mod_cast bd
    have b := abs_le.mp small
    rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with hk|hk|hk
    · have h : (e z).2 = -1 := by rw [yk,hk]; norm_num
      have low := upper_row _ (opp _ mem) (by rw [Prod.snd_neg,h,neg_neg])
      rw [Prod.fst_neg,abs_neg] at low
      linarith
    · have h : (e z).2 = 0 := by rw [yk,hk,Int.cast_zero]
      rw [h,abs_zero,add_zero]
      exact middle z (sub hz) h
    have h : (e z).2 = 1 := by rw [yk,hk,Int.cast_one]
    linarith [upper_row _ mem h]
  refine Subset.antisymm ?_ (fills_hex (body.convex.linear_image e.toLinearEquiv.toLinearMap)
    opp (fun x => (f.top x).mpr) ⟨r,sub hit.mem,Prod.ext xr yr⟩)
  rw [hull]
  change e.toLinearEquiv.toLinearMap '' convexHull ℝ V ⊆ hex
  rw [LinearMap.image_convexHull]
  exact convexHull_min incl convex_hex

end Matheron.DoubleTilt.Turn.MaxSide
