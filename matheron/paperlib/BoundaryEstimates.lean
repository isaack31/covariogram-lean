import DepthSamples
import NormalWeight

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal Pointwise
noncomputable section
namespace Matheron.Surface
open Tails
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
local notation "P" => V × ℝ
variable {K L : Set (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {D : C(EuclideanSpace ℝ (Fin n),EuclideanSpace ℝ (Fin n))}


/-- The remaining normal comparison. All terms are actual integrals
of the given field. No subsequences or densities are assumed. -/
def BoundaryEstimates (hL : Body L) (F : PhysicalField L p D) : Prop :=
  ∃ R : BoundaryFrame hL, ∀ b : Cutoff, b.rOut < 1 / 2 → ∀ ψ : C(V,ℝ), Antisymmetric ψ →
    Tendsto (fun t : ℝ => R.smoothSample (fun i => F.X i) t⁻¹ b ψ -
      ∫ z, R.weight t⁻¹ z * R.normalKernel D b ψ t z ∂R.depths) atTop (𝓝 0)

/-- The window and smooth integrals of the field share a single weak
limit along a subsequence of every sequence of frequencies. -/
theorem BoundaryFrame.extractTrace {hK : Body K} {hL : Body L} {F : PhysicalField L p D}
    (R : BoundaryFrame hL) (hn : 1 ≤ n) (control : F.LayerControl hL)
    (B : BoundaryFrame hK)
    (win : ∀ i v, Tendsto (fun t => R.windowMass v t (F.X i)) (𝓝[>] 0)
      (𝓝 (∫ a, B.point a i * |⟪B.dir a,v⟫| ∂B.law)))
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    ∃ (j : ℕ → ℕ) (M : LayerTrace n), StrictMono j ∧ M.Matching B.trace ∧
      ∀ b : Cutoff, b.rOut < 1 / 2 → ∀ ψ : C(V,ℝ), Antisymmetric ψ →
        Tendsto (fun l => R.smoothSample (fun i => F.X i) (t (j l))⁻¹ b ψ) atTop
          (𝓝 (M.eval b ψ)) := by
  obtain ⟨C,hc,samples⟩ := R.samples control hn
  have lift (t : ℝ) : ∃ u : R.reference.Samples, R.reference.Control C u ∧
      (0 < t → R.Represents (fun i => F.X i) t⁻¹ u) := by
    by_cases ht : 0 < t
    · obtain ⟨u,bd,rep⟩ := samples _ (inv_pos.mpr ht)
      exact ⟨u,bd,fun _ => rep⟩
    obtain ⟨u,bd,_⟩ := samples 1 zero_lt_one
    exact ⟨u,bd,fun v => (ht v).elim⟩
  choose u bd rep using lift
  obtain ⟨j,g,M,hj,hg,e,k⟩ := LayerSpace.extract (u := u ∘ t) hc (fun l => bd (t l))
  have top := ht.comp hj.tendsto_atTop
  have matchEq : M.Matching B.trace := by
    refine matching_of_flux (fun i v => ?_)
    rw [e, B.trace_flux]
    have lim : Tendsto (fun t => R.reference.exitMoment (u t) i v) atTop
        (𝓝 (∫ a, B.point a i * |⟪B.dir a,v⟫| ∂B.law)) :=
      ((win i v).comp tendsto_inv_atTop_nhdsGT_zero).congr'
        ((eventually_gt_atTop 0).mono fun t ht => ((rep t ht).exitMoment i v).symm)
    exact tendsto_nhds_unique (hg.exitMoment i v) (lim.comp top)
  refine ⟨j,M,hj,matchEq,fun b hb ψ odd => ?_⟩
  rw [k b ψ odd]
  refine (hg.smoothMoment b hb ψ).congr' ?_
  filter_upwards [top.eventually (eventually_gt_atTop 0)] with l hl
  exact (rep (t (j l)) hl).smoothMoment b hb ψ

/-- Smooth averages of radial samples are identified before the
comparison with the Fourier gradient. No normal estimate enters here. -/
theorem BoundaryFrame.sample_moments {hK : Body K} {hL : Body L} {F : PhysicalField L p D}
    (R : BoundaryFrame hL) (hn : 1 ≤ n) (control : F.LayerControl hL)
    (B : BoundaryFrame hK)
    (win : ∀ i v, Tendsto (fun t => R.windowMass v t (F.X i)) (𝓝[>] 0)
      (𝓝 (∫ a, B.point a i * |⟪B.dir a,v⟫| ∂B.law)))
    (b : Cutoff) (hb : b.rOut < 1 / 2) (ψ : C(V,ℝ)) (odd : Antisymmetric ψ) :
    Tendsto (fun t : ℝ => R.smoothSample (fun i => F.X i) t⁻¹ b ψ) atTop
      (𝓝 (mass b * areaTest (surface (body hK)) (ψ * hK.support 0))) := by
  apply tendsto_of_subseq_tendsto
  intro t ht
  obtain ⟨j,M,_,matching,conv⟩ := R.extractTrace hn control B win ht
  have eq := conv b hb ψ odd
  rw [matching.eval_eq (all_layer_tests _ _ _) (all_layer_tests _ _ _),
    B.trace_eval b ψ odd, depth_cutoff] at eq
  exact ⟨j,eq⟩

/-- The limits for the even vector tests used in the normal comparison.
The scale tends to infinity without selecting any subsequence. -/
theorem PhysicalPair.smoothSamples {hK : Body K} {hL : Body L}
    (F : PhysicalPair K L) (hn : 1 ≤ n) (A : BoundaryFrame hK) (B : BoundaryFrame hL)
    (b : Cutoff) (hb : b.rOut < 1 / 2) (ψ : C(V,ℝ)) (odd : Antisymmetric ψ) :
    Tendsto (fun t : ℝ => A.smoothSample (fun i => F.left.X i) t⁻¹ b ψ) atTop
      (𝓝 (mass b * areaTest (surface (body hL)) (ψ * hL.support 0))) ∧
    Tendsto (fun t : ℝ => B.smoothSample (fun i => F.right.X i) t⁻¹ b ψ) atTop
      (𝓝 (mass b * areaTest (surface (body hK)) (ψ * hK.support 0))) := by
  obtain ⟨l,r⟩ := F.control hK hL
  exact ⟨A.sample_moments hn l B (fun i v => (F.windows hn A B i v).1) b hb ψ odd,
    B.sample_moments hn r A (fun i v => (F.windows hn A B i v).2) b hb ψ odd⟩

theorem BoundaryEstimates.layers {hK : Body K} {hL : Body L} {F : PhysicalField L p D}
    (h : BoundaryEstimates hL F) (hn : 1 ≤ n) (control : F.LayerControl hL)
    (range : ∀ x, D x ∈ K) (B : BoundaryFrame hK)
    (win : ∀ (R : BoundaryFrame hL) i v,
      Tendsto (fun t => R.windowMass v t (F.X i)) (𝓝[>] 0)
        (𝓝 (∫ a, B.point a i * |⟪B.dir a,v⟫| ∂B.law))) :
    LayerLimits hK (surface (body hK)) (surface (body hL)) D := by
  obtain ⟨R,c⟩ := h
  intro t ht
  obtain ⟨j,M,hj,matchEq,conv⟩ := R.extractTrace hn control B (win R) ht
  refine ⟨j,M,B.trace,hj,matchEq,fun b hb ψ odd =>
    ⟨all_layer_tests _ _ _, all_layer_tests _ _ _, ?_, B.trace_eval b ψ odd⟩⟩
  simp_rw [depth_radial]
  have err := (R.normal_weight_error hK range b ψ).sub (c b hb ψ odd)
  have add := (err.comp (ht.comp hj.tendsto_atTop)).add (conv b hb ψ odd)
  rw [sub_self,zero_add] at add
  refine add.congr' (.of_forall fun l => ?_)
  simp only [Function.comp_apply,sub_sub_sub_cancel_right,sub_add_cancel]
  rfl

end Matheron.Surface
