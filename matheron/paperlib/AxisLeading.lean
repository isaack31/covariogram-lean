import SixBridge
import OriginAxes

/-! A zero of the leading jet would force transverse decay for both
orientations of the same axis. Its real size is then constant by the
two selected growth rates. -/
open Set Filter Polynomial
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Liu

private theorem abs_one {h : ℂ → ℂ} (ray : Ray h) (ne : ∀ z, h z ≠ 0)
    (pos : NoPositiveRate (fun t => h t)) (neg : NoPositiveRate (fun t => h (-(t : ℂ)))) :
    ∀ x : ℝ, ‖h x‖ = 1 := by
  have off (z : ℂ) : mult h z = 0 := by
    rw [ray.mult_eq,analyticOrderAt_eq_zero.mpr (Or.inr (ne z))]
    rfl
  have norm (z : ℂ) : ‖h z‖ = Real.exp (deriv h 0 * z).re := by
    rw [ray.reconstruct z]
    simp [canonical,off,Complex.norm_exp]
  have hi := pos (deriv h 0).re (Eventually.of_forall fun t => by simp [norm])
  have lo := neg (-(deriv h 0).re) (Eventually.of_forall fun t => by simp [norm])
  have zero : (deriv h 0).re = 0 := by linarith
  intro x
  simp [norm,zero]

local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {f : V → ℂ} {u v : E} {K : Set E} {k : ℕ → ℕ} {a : C(E,ℝ)} {d : ℕ}

def TransverseTrace (K : Set E) (u v : E) : Prop :=
  ∀ z : ℂ, ¬ (Tendsto (fun t => tiltTrace K (axis u) (axis v) t z) atTop (𝓝 0) ∧
    Tendsto (fun t => tiltTrace K (axis (-u)) (axis v) t z) atTop (𝓝 0))

private theorem opposite_jet (an : AnalyticOnNhd ℂ f univ) (m : ℕ) (x : V) :
    lineJet f m (axis (-u)) x = (-1 : ℂ)^m * lineJet f m (axis u) x := by
  have neg : (-1:ℂ) • axis u = axis (-u) := by
    ext1 y
    rw [map_neg]
    exact neg_one_mul _
  rw [← neg,lineJet_smul an]

private theorem along_opposite (an : AnalyticOnNhd ℂ f univ) (e : Along f (axis u) d) :
    Along f (axis (-u)) d := by
  intro x t
  rw [map_neg,smul_neg,← neg_smul,e]
  apply Finset.sum_congr rfl
  intro j _
  rw [← map_neg,opposite_jet an,show -t = (-1:ℂ)*t by ring,mul_pow]
  ring

/-- Only the measured transform is used to impose the trace hypothesis. -/
theorem effective_axis (hK : Body K) (div : TransformDivisor K f)
    (an : AnalyticOnNhd ℂ f univ) (test : TransverseTrace K u v) (along : Along f (axis u) d) :
    ∃ n, Along f (axis u) n ∧ ∀ z : ℂ, lineJet f n (axis u) (z • axis v) ≠ 0 := by
  have uni : UniformExpansion f {axis u} := ⟨d,fun i hi => by rw [mem_singleton_iff.mp hi]; exact along⟩
  obtain ⟨n,ex,i,hi,w,nw⟩ := effective_degree uni (div.unit hK) (singleton_nonempty _)
  rw [mem_singleton_iff.mp hi] at nw
  have e : Along f (axis u) n := ex _ rfl
  have live := e.top_at_origin hK div an ⟨u,rfl⟩ nw
  have zero : (0:ℂ) • axis v = 0 := by ext1 x; exact zero_mul _
  refine ⟨n,e,fun z hz => test z ⟨e.trace_zero hK div an ⟨u,rfl⟩ (u := axis v)
    ⟨0,by rwa [zero]⟩ z hz,?_⟩⟩
  apply (along_opposite an e).trace_zero hK div an ⟨-u,rfl⟩ (u := axis v) _ z
  · rw [opposite_jet an,hz,mul_zero]
  exact ⟨0,by rw [zero,opposite_jet an]; exact mul_ne_zero (by simp) live⟩

theorem transverse_size (ht : FiniteType f) (an : AnalyticOnNhd ℂ f univ)
    (sb : ShiftBound f) (hk : StrictMono k) (growth : AxisGrowth f k a)
    (pos : a v = 0) (neg : a (-v) = 0)
    (along : Along f (axis u) d) (live : ∀ z : ℂ, lineJet f d (axis u) (z • axis v) ≠ 0) :
    (∀ x : ℝ, ‖lineJet f d (axis u) ((x:ℂ) • axis v)‖ = ‖lineJet f d (axis u) 0‖) ∧
    ∃ L > (0:ℝ), ∀ x : ℝ, L ≤ ‖f ((x:ℂ) • axis v)‖ := by
  have zero : (0:ℂ) • axis v = 0 := by ext1 x; exact zero_mul _
  let J := lineJet f d (axis u)
  have nz : J 0 ≠ 0 := by simpa only [zero] using live 0
  let h (z : ℂ) := J (z • axis v) / J 0
  have ray : Ray h := by
    simpa only [h,J,zero_add] using (ht.jet an d (axis u)).shifted_ray
      (analytic_lineJet an d _) 0 (axis v) nz
  obtain ⟨B,hB⟩ := along.jet_bound ⟨u,rfl⟩ sb
  obtain ⟨A,ax,lim⟩ := growth
  let b := ‖(d.factorial : ℂ)⁻¹‖ * ‖J 0‖
  have pb : 0 < b := mul_pos (norm_pos_iff.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero _)))) (norm_pos_iff.mpr nz)
  have bound (t : ℝ) : b * ‖h t‖ ≤ Real.exp B * ‖f ((t:ℂ) • axis v)‖ := by
    have r := hB (t • v)
    rw [reversedJet_zero,norm_mul,← axis_scale] at r
    unfold h b
    rw [norm_div,mul_assoc,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr nz)]
    exact r
  have real (t : ℝ) : ‖h t‖ ≤ Real.exp (B - Real.log b) * Real.exp (A (t • v)) := by
    rw [Real.exp_sub,Real.exp_log pb,div_mul_eq_mul_div,le_div_iff₀ pb,mul_comm]
    have r := bound t
    rwa [axis_scale,ax,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at r
  have yes : NoPositiveRate (fun t => h t) :=
    noPositiveRate_of_growth hk lim pos (Eventually.of_forall real)
  have no : NoPositiveRate (fun t => h (-(t:ℂ))) := by
    refine noPositiveRate_of_growth (C := B-Real.log b) hk lim neg (Eventually.of_forall fun t => ?_)
    simpa only [Complex.ofReal_neg,neg_smul,smul_neg] using real (-t)
  have one := abs_one ray (fun z => div_ne_zero (live z) nz) yes no
  constructor
  · intro x
    have h1 := one x
    unfold h at h1
    rwa [norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr nz)] at h1
  refine ⟨b/Real.exp B,div_pos pb (Real.exp_pos _),fun x => ?_⟩
  rw [div_le_iff₀ (Real.exp_pos _),mul_comm]
  simpa only [one,mul_one] using bound x

end Matheron.Liu
