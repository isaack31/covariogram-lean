import MixedRayTest
import PairedIndices

/-! From the normalized mixed estimate to homothety for each
nonpolygonal sum and polygonality of two varying contact families. -/
open Set Filter ConvexBody Matheron.Boundary Matheron.Liu Matheron.Mean
  Matheron.Spectrum Matheron.FourRays
open scoped Real Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {A B : Figure} {a b : X} {m : ℕ → ℕ}

private theorem log_pair {F : X → ℂ → ℂ} {r : ℕ → ℝ} {w : X}
    (origin : F w 0 ≠ 0) (sites : OnSites (F w) r) {t : ℝ} (ht : 0 < t) :
    0 < oppositePair (F w) t ∧
    Real.log (oppositePair (F w) t) = oppositeLog F w t - 2*Real.log ‖F w 0‖ := by
  have off (z : ℂ) (nz : z.re ≠ 0) : F w z ≠ 0 := by
    intro hit
    obtain ⟨i,hi|hi⟩ := sites z hit <;> apply nz <;> simp [hi,imaginary]
  have p := norm_pos_iff.mpr (off t (by simpa using ht.ne'))
  have n := norm_pos_iff.mpr (off (-↑t) (by simpa using ht.ne'))
  have z := norm_pos_iff.mpr origin
  unfold oppositePair oppositeLog
  rw [norm_div,norm_mul,norm_pow]
  exact ⟨by positivity,by rw [Real.log_div (mul_pos p n).ne' (pow_ne_zero _ z.ne'),
    Real.log_mul p.ne' n.ne',Real.log_pow,Nat.cast_ofNat]⟩

private theorem sinh_bound {t : ℝ} (h : 1 ≤ t) : (Real.sinh t/t)^2 ≤ Real.exp (2*t) := by
  have p := Real.exp_pos t
  have low : 0 ≤ Real.sinh t := by
    rw [Real.sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
  have high : Real.sinh t ≤ Real.exp t := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-t)]
  rw [two_mul,Real.exp_add,← sq]
  exact pow_le_pow_left₀ (div_nonneg low (by linarith)) ((div_le_self low h).trans high) _

theorem BranchData.mixed_bound (d : BranchData m A B a b) (np : Nonpolygon (A+B)) :
    MixedBound (A+B) d.F d.G := by
  intro u v hu hv c hc
  let k := 2*Real.log ‖d.F u 0‖ + 2*Real.log ‖d.G v 0‖
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (k/(c-2))] with t large bound
  have ht := zero_lt_one.trans_le large
  obtain ⟨pf,ef⟩ := log_pair (d.left.origin u) (d.supported np hu).1 ht
  obtain ⟨pg,eg⟩ := log_pair (d.right.origin v) (d.supported np hv).2 ht
  have le := (Real.log_le_iff_le_exp (mul_pos pf pg)).mpr
    ((d.mixed_euler np hu hv ht).trans (sinh_bound large))
  rw [Real.log_mul pf.ne' pg.ne',ef,eg] at le
  have ck := (div_le_iff₀ (sub_pos.mpr hc)).mp bound
  unfold k at ck
  linarith only [le,ck]

local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)
variable {φ : E ≃L[ℝ] Coords} {K L : Set E} {p q : E}
    {f g : V → ℂ} {I J : Set (X × X)} {C : Family I} {D : Family J}

theorem RayGrid.alternative (h : RayGrid K f g p q m φ C D) (hK : Body K)
    (fac : Factorization K L f g) (hk : StrictMono m) (grid : CentredGrid C D)
    (i : C.idx) (j : D.idx) : ContactAlternative (C.sets i) (D.sets j) := by
  intro bad
  obtain ⟨d⟩ := h.branches hK fac grid i j bad
  exact d.dilates hk (C.symmetric i) (D.symmetric j) (d.mixed_bound
    ⟨grid.body i j,CentredGrid.symmetry C D i j,bad⟩)

/-- Both families are considered after restriction to the same grid.
A finite convex hull may be a point or a segment. -/
theorem RayGrid.polygonal (h : RayGrid K f g p q m φ C D) (hK : Body K)
    (fac : Factorization K L f g) (hk : StrictMono m) (grid : CentredGrid C D)
    (left : ¬ C.Fixed) (right : ¬ D.Fixed) : C.Polygonal ∧ D.Polygonal :=
  grid.polygonal_of_linked (fun _ _ agree i j ni nj =>
    agree i j ni nj (h.alternative hK fac hk grid i j)) left right

/-- Both assertions of Corollary 98 on one grid. The factors for a
pair of sections are chosen before the two directions and the scale. -/
theorem RayGrid.corollary98 (h : RayGrid K f g p q m φ C D) (hK : Body K)
    (fac : Factorization K L f g) (hk : StrictMono m) (grid : CentredGrid C D) :
    (∀ i j, ¬ FiniteHull (C.sets i + D.sets j) →
      ∃ d : BranchData m (C.shape i) (D.shape j) (C.shift i) (D.shift j),
        ∀ u v : X, (C.shape i + D.shape j).innerSupportFun u = 1 →
          (C.shape i + D.shape j).innerSupportFun v = 1 → ∀ t : ℝ, 0 < t →
          ‖d.F u t * d.F u (-t) * (d.G v t * d.G v (-t)) / (d.F u 0 ^ 2 * d.G v 0 ^ 2)‖ ≤
            (Real.sinh t / t)^2) ∧
    (¬ C.Fixed → ¬ D.Fixed → C.Polygonal ∧ D.Polygonal) := by
  refine ⟨?_,h.polygonal hK fac hk grid⟩
  intro i j bad
  obtain ⟨d⟩ := h.branches hK fac grid i j bad
  refine ⟨d,fun u v hu hv t ht => ?_⟩
  rw [← div_mul_div_comm,norm_mul]
  exact d.mixed_euler ⟨grid.body i j,CentredGrid.symmetry C D i j,bad⟩ hu hv ht

end Matheron.DoubleTilt
