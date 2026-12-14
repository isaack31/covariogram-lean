import DepthTrace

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

open Convex TauCeti
variable {hK : Body K}
namespace BoundaryFrame
variable (B : BoundaryFrame hK)

open Caps

/-- The comparison field on the other body is continuous. Its limiting
window integral is the geometric flux of the boundary point. -/
theorem continuous_exit (hn : 1 ≤ n) (v : V) {f : V → ℝ} (c : Continuous f) :
    Tendsto (fun t : ℝ => exits K (t • v) f / t) (𝓝[>] 0)
      (𝓝 (∫ u, f (B.point u) * |⟪B.dir u,v⟫| ∂B.law)) := by
  obtain ⟨R,b⟩ := hK.compact.exists_bound_of_continuousOn (c.pow 2).continuousOn
  obtain ⟨C,hc,s⟩ := shell_volume hK
  have i : IntegrableOn (fun x => f x ^ 2) K volume :=
    (c.pow 2).continuousOn.integrableOn_compact hK.compact
  have lp := (memLp_two_iff_integrable_sq c.aestronglyMeasurable).mpr i
  have le (r : ℝ) (hr : 0 < r) : (∫ x in shell hK r, f x ^ 2) ≤ |R| * C*r := by
    have sub : shell hK r ⊆ K := fun _ h => h.1
    have j : IntegrableOn (fun _ => |R|) (shell hK r) volume :=
      continuous_const.continuousOn.integrableOn_compact (shell_compact hK r)
    calc
      _ ≤ ∫ _ in shell hK r, |R| := by
        apply setIntegral_mono_on (i.mono_set sub) j (shell_compact hK r).measurableSet
        intro x hx
        exact (le_abs_self _).trans ((b x hx.1).trans (le_abs_self R))
      _ ≤ _ := by
        rw [setIntegral_const,smul_eq_mul,mul_comm _ |R|,mul_assoc]
        exact mul_le_mul_of_nonneg_left (s r hr) (abs_nonneg _)
  have e := B.exit_error hn v c.measurable lp (by positivity : 0 ≤ |R| * C) le
  simpa only [sub_add_cancel,zero_add] using e.add (B.continuous_window v c)

variable {L : Set (EuclideanSpace ℝ (Fin n))} {hL : Body L} {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {D : C(EuclideanSpace ℝ (Fin n),EuclideanSpace ℝ (Fin n))}

theorem physical_exit (hn : 1 ≤ n) (A : BoundaryFrame hL)
    {F : PhysicalField K p D} (h : F.LayerControl hK) (i : Fin n) (v : V)
    (exit : ∀ a, exits K a (F.X i) = exits L a (fun x => x i)) :
    Tendsto (fun t => B.windowMass v t (F.X i)) (𝓝[>] 0)
      (𝓝 (∫ u, A.point u i * |⟪A.dir u,v⟫| ∂A.law)) := by
  obtain ⟨_,C,_,hc,s⟩ := h
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.compact.measure_lt_top.ne
  have l (j) := (Lp.memLp (F.X j)).integrable_sq
  have major : IntegrableOn (fun x => 1 + ∑ j, F.X j x ^ 2) K volume :=
    (integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ (fun j _ => l j))
  have em (r : ℝ) (hr : 0 < r) : (∫ x in shell hK r, F.X i x ^ 2) ≤ C*r := by
    have sub : shell hK r ⊆ K := fun _ h => h.1
    have li : IntegrableOn (fun x => F.X i x ^ 2) K volume := l i
    refine le_trans (integral_mono (li.mono_set sub) (major.mono_set sub) ?_) (s r hr).2
    intro x
    exact (Finset.single_le_sum (f := fun j => F.X j x ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have d := B.exit_error hn v (Lp.stronglyMeasurable (F.X i)).measurable (Lp.memLp (F.X i)) hc em
  simp_rw [exit] at d
  have lim := A.continuous_exit hn v (f := fun x => x i) (by fun_prop)
  simpa only [sub_sub_cancel,sub_zero] using lim.sub d

end BoundaryFrame

/-- The two window limits use the physical Fourier fields and the
boundary law of the opposite body. No trace hypotheses are needed. -/
theorem PhysicalPair.windows {L : Set (EuclideanSpace ℝ (Fin n))} {hL : Body L}
    (F : PhysicalPair K L) (hn : 1 ≤ n) (A : BoundaryFrame hK) (B : BoundaryFrame hL)
    (i : Fin n) (v : V) :
    Tendsto (fun t => A.windowMass v t (F.left.X i)) (𝓝[>] 0)
      (𝓝 (∫ u, B.point u i * |⟪B.dir u,v⟫| ∂B.law)) ∧
    Tendsto (fun t => B.windowMass v t (F.right.X i)) (𝓝[>] 0)
      (𝓝 (∫ u, A.point u i * |⟪A.dir u,v⟫| ∂A.law)) := by
  obtain ⟨l,r⟩ := F.control hK hL
  exact ⟨A.physical_exit hn B (F := F.left) l i v (fun a => (F.exits hK hL a i).1),
    B.physical_exit hn A (F := F.right) r i v (fun a => (F.exits hK hL a i).2)⟩

end Matheron.Surface
