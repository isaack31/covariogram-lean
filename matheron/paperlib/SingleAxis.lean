import AxisFace
import AxisStrip

/-! When a single direction has finite common zeros, a transverse
nondecay condition on the physical transform replaces the other axis. -/
open Set Filter Metric Polynomial
open scoped Topology RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Matheron.Liu

private theorem from_power {h : ℂ → ℂ} (ct : Continuous h) {n : ℕ}
    (power : ∀ x : ℝ, x ≠ 0 → ∀ t : ℝ, 1 ≤ t → ‖h ((x:ℂ)*t)‖ ≤ ‖h x‖ * t^n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖h x‖ ≤ C * ‖1 + (-x) * Complex.I‖^n := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (ct.comp Complex.continuous_ofReal).continuousOn
  let C := max B 1
  have pos : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  have bd (x : ℝ) (hx : |x| ≤ 1) : ‖h x‖ ≤ C := (hB x (abs_le.mp hx)).trans (le_max_left _ _)
  refine ⟨C,pos,fun x => ?_⟩
  let w := 1 + (-x) * Complex.I
  have one : 1 ≤ ‖w‖ := by simpa [w] using Complex.re_le_norm w
  have le : |x| ≤ ‖w‖ := by simpa [w] using Complex.abs_im_le_norm w
  rcases le_total |x| 1 with small|large
  · exact (bd x small).trans (le_mul_of_one_le_right pos.le (one_le_pow₀ one))
  have p := zero_lt_one.trans_le large
  let y := x / |x|
  have e : y * |x| = x := div_mul_cancel₀ _ p.ne'
  have sy : |y| = 1 := by rw [show y = x / |x| from rfl,abs_div,abs_abs,div_self p.ne']
  have ny := abs_pos.mp (show 0 < |y| by rw [sy]; norm_num)
  have b := power y ny _ large
  rw [← Complex.ofReal_mul,e] at b
  exact b.trans (mul_le_mul (bd y sy.le) (pow_le_pow_left₀ p.le le n) (pow_nonneg p.le _) pos.le)

local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {f : V → ℂ} {u v p : E} {K L : Set E} {k : ℕ → ℕ} {a : C(E,ℝ)} {d : ℕ}

private theorem transverse_power (hK : Body K) (div : TransformDivisor K f)
    (an : AnalyticOnNhd ℂ f univ) (along : Along f (axis u) d)
    (live : ∀ z : ℂ, lineJet f d (axis u) (z • axis v) ≠ 0)
    (top : ∀ x : ℝ, ‖lineJet f d (axis u) ((x:ℂ) • axis v)‖ = ‖lineJet f d (axis u) 0‖) :
    ∃ n : ℕ, ∀ x : ℝ, x ≠ 0 → ∀ t : ℝ, 1 ≤ t →
      ‖f (((x:ℂ)*t) • axis v)‖ ≤ ‖f ((x:ℂ) • axis v)‖ * t^n := by
  let b (j : ℕ) (z : ℂ) := (j.factorial:ℂ)⁻¹ * lineJet f j (axis u) (z • axis v)
  have zero : (0:ℂ) • axis v = 0 := by ext1 w; exact zero_mul _
  have orig (z : ℂ) : b 0 z = f (z • axis v) := by
    have e : (0:ℂ) • axis u = 0 := by ext1 w; exact zero_mul _
    simp [b,lineJet,e]
  have no (j : ℕ) : Differentiable ℂ (b j) := by
    have dj : Differentiable ℂ (lineJet f j (axis u)) :=
      fun z => (analytic_lineJet an j (axis u) z (mem_univ _)).differentiableAt
    unfold b
    fun_prop
  have nz (z) : b d z ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) (live z)
  have size (x : ℝ) : ‖b d x‖ = ‖b d 0‖ := by simp only [b,norm_mul,top,zero]
  have avoids (z) (hz : radialSector z) (t : ℝ) :
      (∑ j ∈ Finset.range (d+1), b j z * ((t:ℂ)*z)^j) ≠ 0 := by
    intro h
    obtain ⟨g,_,eg⟩ := div
    have kill : exponentialTransform K (0 + z • axis (v+t • u)) = 0 := by
      rw [eg,zero_add,map_add,← axis_scale,smul_add,smul_smul,mul_comm z,along]
      exact mul_eq_zero_of_left h _
    exact hz.not_ge (sector_six hK 0 _ z (fun _ _ => by simp) kill).1
  simpa only [orig] using power_on_sector nz no size avoids

theorem transverse_along (hK : Body K) (div : TransformDivisor K f)
    (ht : FiniteType f) (an : AnalyticOnNhd ℂ f univ)
    (herm : ∀ z, f (bar z) = conj (f z)) (sb : ShiftBound f) (hk : StrictMono k)
    (growth : AxisGrowth f k a) (pos : a v = 0) (neg : a (-v) = 0)
    (test : TransverseTrace K u v) (along : Along f (axis u) d) :
    ∃ n, Along f (axis v) n := by
  obtain ⟨l,ex,live⟩ := effective_axis hK div an test along
  obtain ⟨top,M,pm,lo⟩ := transverse_size ht an sb hk growth pos neg ex live
  obtain ⟨n,power⟩ := transverse_power hK div an ex live top
  let h (z : ℂ) := f (z • axis v)
  have df : Differentiable ℂ f := fun z => (an z (mem_univ _)).differentiableAt
  have dh : Differentiable ℂ h := df.comp (by fun_prop : Differentiable ℂ (fun z : ℂ => z • axis v))
  obtain ⟨C,pc,bd⟩ := from_power dh.continuous power
  have sym (z : ℂ) : h (conj z) = conj (h z) := by
    have path : bar (z • axis v) = conj z • axis v := by
      ext1 x
      change conj (z * (⟪v,x⟫:ℂ)) = conj z * (⟪v,x⟫:ℂ)
      simp
    unfold h
    rw [← herm,path]
  have kill (z) (hz : f z = 0) : exponentialTransform K z = 0 := by
    obtain ⟨g,_,eg⟩ := div
    rw [eg,hz,zero_mul]
  have cone (z : ℂ) (hz : h z = 0) : |z.re| ≤ 512*|z.im| :=
    (sector_six hK 0 v z (fun _ _ => by simp) (by rw [zero_add]; exact kill _ hz)).1
  have rate (x : ℝ) (_ : x ≠ 0) : Tendsto (fun t : ℝ =>
      Real.log ‖h ((t:ℂ)*x)‖/t) atTop (𝓝 0) := by
    have lower (t : ℝ) : M ≤ ‖h ((t:ℂ)*x)‖ := by rw [← Complex.ofReal_mul]; exact lo _
    exact scaled_rate pc bd x ⟨M,pm,Eventually.of_forall lower⟩
      (fun t => norm_pos_iff.mp (pm.trans_le (lower t)))
  obtain ⟨A,R,ha,hr,bound⟩ := ht
  have up (z : ℂ) : ‖h z‖ ≤ (A+1)*Real.exp (R*‖axis v‖*‖z‖) := by
    refine (bound _).trans ?_
    rw [norm_smul,mul_comm ‖z‖,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  obtain ⟨P,_,eq⟩ := polynomial_in_cone dh sym (by linarith : 0 < A+1)
    (mul_nonneg hr (norm_nonneg _)) pc.le up bd cone rate
  exact ⟨P.natDegree,along_origin hK ⟨A,R,ha,hr,bound⟩ an herm sb kill (congrFun eq)⟩

/-- No common-zero test is made in the second direction. -/
def SingleAxis (K L : Set E) (a : C(E,ℝ)) : Prop :=
  ∃ u ∈ (directions (summand a))ᗮ, ∃ v ∈ (directions (summand a))ᗮ,
    (∀ i ∈ horizontal a, ∃ s t : ℂ, i = s • axis u + t • axis v) ∧
      FiniteAxis K L u ∧ TransverseTrace K u v

theorem SingleAxis.of_face (hK : Body K)
    (hu : u ∈ (directions (summand a))ᗮ) (hv : v ∈ (directions (summand a))ᗮ)
    (span : ∀ i ∈ horizontal a, ∃ s t : ℂ, i = s • axis u + t • axis v)
    (finite : FiniteAxis K L u) {c : ℝ}
    (face : ∀ x ∈ K, ⟪u,x⟫ = hK.support 0 u → ⟪v,x⟫ = c) : SingleAxis K L a :=
  ⟨u,hu,v,hv,span,finite,trace_of_face hK face⟩

/-- On any fixed spanning pair with transverse nondecay, the zeros of the
selected factor on the first line give an exact test for uniform expansion. -/
theorem expansion_iff_factor_translate (y : E)
    (hu : u ∈ (directions (summand a))ᗮ) (hv : v ∈ (directions (summand a))ᗮ)
    (span : ∀ i ∈ horizontal a, ∃ s t : ℂ, i = s • axis u + t • axis v)
    (trace : TransverseTrace K u v)
    (hK : Body K) (div : TransformDivisor K f)
    (hp : p ∈ summand a) (ht : FiniteType f) (an : AnalyticOnNhd ℂ f univ)
    (herm : ∀ z, f (bar z) = conj (f z)) (sb : ShiftBound f)
    (hk : StrictMono k) (growth : CenteredGrowth f k a) :
    UniformExpansion (recentered f p) (horizontal a) ↔
      Set.Finite {z : ℂ | f (axis y + z • axis u) = 0} := by
  constructor
  · rintro ⟨n,h⟩
    have hor : axis u ∈ horizontal a := by
      intro x hx
      change (⟪u,x⟫ : ℂ) = 0
      rw [((directions (summand a)).mem_orthogonal' u).mp hu x hx,Complex.ofReal_zero]
    obtain ⟨P,_,val⟩ := (show Along (recentered f p) (axis u) n from h _ hor).polynomial (axis y)
    have nz : P ≠ 0 := by
      intro bad
      have sm : (0 : ℂ) • axis u = 0 := by ext1 w; exact zero_mul _
      obtain ⟨A,ax,_⟩ := sb.recenter p
      have zero : recentered f p (axis y) = 0 := by simpa [bad,sm] using val 0
      rw [ax,Complex.ofReal_eq_zero] at zero
      exact (Real.exp_pos _).ne' zero
    refine (Polynomial.finite_setOfPred_isRoot nz).subset fun z hz => ?_
    change P.eval z = 0
    change f (axis y + z • axis u) = 0 at hz
    rw [← val,recentered,hz,zero_mul]
  intro fin
  obtain ⟨_,i⟩ := factor_along_translate fin hK hu hp ht an herm sb hk growth (fun z hz => by
    obtain ⟨_,_,eq⟩ := div
    rw [eq,hz,zero_mul])
  obtain ⟨g,zero⟩ := growth p hp
  have real (z) : recentered f p (bar z) = conj (recentered f p z) := by
    rw [recentered,recentered,herm,bar_apply,map_mul,← Complex.exp_conj,map_neg]
  obtain ⟨_,j⟩ := transverse_along hK (div.recenter p) (ht.recenter p)
    (analytic_recentered an p) real (sb.recenter p) hk g (zero _ hv)
    (zero _ (Submodule.neg_mem _ hv)) trace i
  exact expansion_of_two (analytic_recentered an p) i j span

theorem expansion_iff_factor_axis
    (hu : u ∈ (directions (summand a))ᗮ) (hv : v ∈ (directions (summand a))ᗮ)
    (span : ∀ i ∈ horizontal a, ∃ s t : ℂ, i = s • axis u + t • axis v)
    (trace : TransverseTrace K u v)
    (hK : Body K) (div : TransformDivisor K f)
    (hp : p ∈ summand a) (ht : FiniteType f) (an : AnalyticOnNhd ℂ f univ)
    (herm : ∀ z, f (bar z) = conj (f z)) (sb : ShiftBound f)
    (hk : StrictMono k) (growth : CenteredGrowth f k a) :
    UniformExpansion (recentered f p) (horizontal a) ↔
      Set.Finite {z : ℂ | f (z • axis u) = 0} := by
  simpa only [map_zero,zero_add] using
    expansion_iff_factor_translate 0 hu hv span trace hK div hp ht an herm sb hk growth

theorem SingleAxis.expansion (test : SingleAxis K L a)
    (hK : Body K) (div : TransformDivisor K f)
    (hp : p ∈ summand a) (ht : FiniteType f) (an : AnalyticOnNhd ℂ f univ)
    (herm : ∀ z, f (bar z) = conj (f z)) (sb : ShiftBound f)
    (hk : StrictMono k) (growth : CenteredGrowth f k a)
    (share : ∀ z, f z = 0 → exponentialTransform K z = 0 ∧ exponentialTransform L (-z) = 0) :
    UniformExpansion (recentered f p) (horizontal a) := by
  obtain ⟨u,hu,v,hv,span,finite,trace⟩ := test
  exact (expansion_iff_factor_axis hu hv span trace hK div hp ht an herm sb hk growth).mpr
    (finite.subset fun _ hz => share _ hz)

end Matheron.Liu
