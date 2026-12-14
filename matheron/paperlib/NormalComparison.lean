import PhysicalCaps
import BoundaryEstimates
import PlaneNormal

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal Pointwise
noncomputable section
namespace Matheron.Surface
open Tails
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
local notation "P" => V × ℝ
variable {K : Set (EuclideanSpace ℝ (Fin n))}

variable {hK : Body K}
namespace BoundaryFrame
variable (B : BoundaryFrame hK)

open Caps PhysicalField

/-- Clamping off the active part of the ray makes the same integrable envelope
valid for both families of test functions. -/
def moving (γ : ℝ) (r : V → V) (t : ℝ) (z : S × ℝ) : P :=
  (B.picked r t z, max (γ*z.2) (B.offset r t z))

theorem moving_admissible (γ : ℝ) {r : V → V} (mr : Measurable r)
    (ur : ∀ x, ‖r x‖ = 1) (t : ℝ) : B.Admissible γ (B.moving γ r t) := by
  refine ⟨?_,.of_forall fun z => ⟨ur (B.depthPoint t⁻¹ z),le_max_left _ _⟩⟩
  have mp : Measurable (B.picked r t) := mr.comp (B.depthPoint_meas t⁻¹)
  have c : Continuous (fun q : V × V => t * depth hK q.1 q.2) := by unfold depth;fun_prop
  have mo := c.measurable.comp (mp.prodMk (B.depthPoint_meas t⁻¹))
  simp only [Function.comp_def] at mo
  unfold moving offset
  exact mp.prodMk ((measurable_const (a := γ) |>.mul measurable_snd).max mo)

theorem moving_limit {γ : ℝ} (le : γ ≤ 1) {Q : ℕ → Patch hK}
    (cover : ∀ᵐ a ∂B.law, ∀ᶠ j in atTop, (B.point a,B.dir a) ∈ (Q j).graph)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (pt : ∀ j, 0 < t j) {r : ℕ → V → V}
    (app : ∀ j, Approximation hK B.centre (Q j) (j+1) (t j) (r j)) :
    ∀ᵐ z ∂B.depths, Tendsto (fun j => B.moving γ (r j) (t j) z) atTop
      (𝓝 (B.projection z)) := by
  have s : ∀ᵐ z ∂B.depths, 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  have e : ∀ᵐ z ∂B.depths, B.height z.1 = depth hK (B.dir z.1) B.centre :=
    Measure.quasiMeasurePreserving_fst.ae B.height_support
  have a : ∀ᵐ z ∂B.depths, ∀ᶠ j in atTop, (B.point z.1,B.dir z.1) ∈ (Q j).graph :=
    Measure.quasiMeasurePreserving_fst.ae cover
  filter_upwards [s,e,a] with z hz eq ha
  obtain ⟨u,d⟩ := B.plane_limit ht pt app z ha eq
  have l := (tendsto_const_nhds (x := γ*z.2)).max d
  rw [max_eq_right (mul_le_of_le_one_left hz.le le)] at l
  exact u.prodMk_nhds l

variable {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {D : C(EuclideanSpace ℝ (Fin n),EuclideanSpace ℝ (Fin n))} {R : ℝ}
    {F : PhysicalField K p D}

def pairing (F : PhysicalField K p D) (b : Cutoff) (ψ : C(V,ℝ)) (t : ℝ) (M : S × ℝ → P) :=
  (∑ i, ∫ z, layerTest b ψ i (M z) * B.sample t⁻¹ (F.X i) z ∂B.depths) -
    ∫ z, B.compared D b ψ t M z ∂B.depths

theorem pairing_limit (hn : 1 ≤ n) (h : F.LayerControl hK)
    {ζ : C(V,ℝ)} (der : ∀ x, HasFDerivAt ζ (innerSL ℝ (D x)) x)
    (bd : ∀ x, ‖D x‖ ≤ R) (b : Cutoff) (hb : b.rOut < 1 / 2) (ψ : C(V,ℝ))
    {γ : ℝ} (pγ : 0 < γ) (le : γ ≤ 1) {t : ℕ → ℝ} (pt : ∀ j, 0 < t j)
    {M : ℕ → S × ℝ → P} (m : ∀ j, B.Admissible γ (M j))
    (lim : ∀ᵐ z ∂B.depths, Tendsto (fun j => M j z) atTop (𝓝 (B.projection z))) :
    Tendsto (fun j => B.pairing F b ψ (t j) (M j) - B.pairing F b ψ (t j) B.projection)
      atTop (𝓝 0) := by
  have a := tendsto_finsetSum Finset.univ (fun i _ => B.layer_limit hn h b ψ pγ le pt m lim i)
  have d := a.sub (B.compared_limit der bd b hb ψ pγ le pt m lim)
  rw [Finset.sum_const_zero, sub_zero] at d
  refine d.congr fun j => ?_
  rw [Finset.sum_sub_distrib,sub_sub_sub_comm]
  rfl

theorem pairing_selected (hn : 1 ≤ n) (h : F.LayerControl hK)
    (bd : ∀ x, ‖D x‖ ≤ R) (b : Cutoff) (ψ : C(V,ℝ)) {γ : ℝ} (pγ : 0 < γ)
    {t : ℝ} (ht : 0 < t) {r : V → V} (mr : Measurable r) (ur : ∀ x, ‖r x‖ = 1)
    (meas : Measurable (F.selected hK b ψ t r))
    (lower : ∀ᵐ z ∂B.depths, ∀ t : ℝ, 0 < t → B.weight t⁻¹ z ≠ 0 →
      ∀ u : V, ‖u‖ = 1 → γ*z.2 ≤ t * depth hK u (B.depthPoint t⁻¹ z)) :
    (∫ x in K, F.selected hK b ψ t r x) =
      t⁻¹ * B.pairing F b ψ t (B.moving γ r t) := by
  have m := B.moving_admissible γ mr ur t
  obtain ⟨G,ig,est⟩ := B.compared_bound bd b ψ pγ
  have ji := ig.mono' (B.compared_meas D b ψ t m.1).aestronglyMeasurable (est t ht _ m)
  have ii := fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
    B.layer_int hn h b ψ i pγ (inv_pos.mpr ht) m
  rw [B.depth_integral hn (inv_pos.mpr ht) meas,pairing,
    ← integral_finsetSum _ ii,← integral_sub (integrable_finsetSum _ ii) ji]
  congr 1
  apply integral_congr_ae
  filter_upwards [lower] with z l
  by_cases hw : B.weight t⁻¹ z = 0
  · simp [compared,sample,hw]
  have e : γ*z.2 ≤ B.offset r t z := l t ht hw _ (ur _)
  simp only [compared,sample,layerTest,moving,max_eq_right e]
  simp only [offset,picked,selected,PhysicalField.residual,component,mul_sub]
  congr 1
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end BoundaryFrame

variable {L : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {D : C(EuclideanSpace ℝ (Fin n),EuclideanSpace ℝ (Fin n))}

/-- Pass from finite families of tangent planes to the true normal. For each
sequence of frequencies the patches and the accuracy are chosen diagonally. -/
theorem PhysicalField.boundary_estimates (F : PhysicalField K p D) (hn : 1 ≤ n)
    (hK : Body K) (en : F.EnergyBound) {ζ : C(V,ℝ)}
    (der : ∀ x, HasFDerivAt ζ (innerSL ℝ (D x)) x)
    {R : ℝ} (bd : ∀ x, ‖D x‖ ≤ R) : BoundaryEstimates hK F := by
  obtain ⟨B⟩ := boundary_frame hn hK
  obtain ⟨Q,ne,cover⟩ := B.exhausted hn
  obtain ⟨γ,pγ,le,lower⟩ := B.depth_lower
  have h := PhysicalField.control hK en
  refine ⟨B,fun b hb ψ _ => ?_⟩
  apply tendsto_of_subseq_tendsto
  intro t ht
  obtain ⟨φ,mono,pr⟩ := extraction_forall_of_eventually fun j : ℕ =>
    ht.eventually ((eventually_gt_atTop 0).and
      (F.choose_planes hK der bd en B.centre_interior b hb ψ (Q j) (ne j)
        (A := (j:ℝ)+1) (by simp) (ε := 1/((j:ℝ)+1)) (by positivity)))
  let w := t ∘ φ
  have pw (j) : 0 < w j := (pr j).1
  choose r app mf bound using fun j => (pr j).2
  let M := fun j => B.moving γ (r j) (w j)
  have m (j) : B.Admissible γ (M j) :=
    B.moving_admissible γ (app j).1 (app j).2.1 (w j)
  have lim := B.moving_limit le cover (ht.comp mono.tendsto_atTop) pw app
  have a : Tendsto (fun j => B.pairing F b ψ (w j) (M j)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (.of_forall fun j => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have c : |∫ x in K, F.selected hK b ψ (w j) (r j) x| ≤ 1/((j:ℝ)+1) * (w j)⁻¹ :=
      bound j
    rw [B.pairing_selected hn h bd b ψ pγ (pw j) (app j).1 (app j).2.1 (mf j) lower,
      abs_mul,abs_of_pos (inv_pos.mpr (pw j)),mul_comm (1/_)] at c
    rw [Real.norm_eq_abs]
    exact le_of_mul_le_mul_left c (inv_pos.mpr (pw j))
  have d := a.sub (B.pairing_limit hn h der bd b hb ψ pγ le pw m lim)
  rw [sub_zero] at d
  refine ⟨φ,d.congr fun j => ?_⟩
  rw [sub_sub_cancel]
  simp only [BoundaryFrame.pairing,BoundaryFrame.compared_true,BoundaryFrame.smoothSample,w,
    Function.comp_def]

theorem PhysicalPair.estimates (F : PhysicalPair K L) (hn : 1 ≤ n)
    (hK : Body K) (hL : Body L) : BoundaryEstimates hK F.left ∧ BoundaryEstimates hL F.right := by
  obtain ⟨l,r⟩ := F.energy hK hL
  obtain ⟨_,hS⟩ := hK.compact.isBounded.exists_norm_le
  obtain ⟨_,hT⟩ := hL.compact.isBounded.exists_norm_le
  exact ⟨F.left.boundary_estimates hn hK l (derivativeField_spec _ _) fun x =>
    hT _ (F.first.field_mem hK hL F.second F.weight F.pair.smoothA F.pair.smoothB x),
    F.right.boundary_estimates hn hL r (derivativeField_spec _ _) fun x =>
    hS _ (F.second.field_mem hL hK F.first F.weight.symm F.pair.smoothA
      (smooth_reflect F.pair.smoothB) x)⟩

end Matheron.Surface
