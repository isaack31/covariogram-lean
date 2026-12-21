import FirstRows
import OrderQuotient

/-! Continuity of a parameter-dependent polynomial row across zeros
of its complementary factor. No continuity of the choice of polynomials
is assumed. -/
open Set Filter Metric Polynomial
open scoped Topology
noncomputable section
namespace Matheron.Liu

variable {X : Type} [TopologicalSpace X]

/-- Joint continuity off a fibrewise discrete set suffices when each
slice is entire. The maximum principle is applied to a difference. -/
private theorem across_zeros {F H : X × ℂ → ℂ}
    (af : ∀ x, Differentiable ℂ (fun z => F (x,z)))
    (ah : ∀ x, Differentiable ℂ (fun z => H (x,z))) (live : ∀ x, H (x,0) ≠ 0)
    (good : ∀ p, H p ≠ 0 → ContinuousAt F p) : Continuous F := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x,z⟩
  let L : ℝ × ℂ → ℂ := fun u => H (x,u.2)
  have cl : Continuous L := (ah x).continuous.comp continuous_snd
  obtain ⟨r,pr,c,pc,rim⟩ := uniform_circle cl
    (fun w _ => (ah x).analyticAt w) ⟨0,live x⟩ z
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have sm : ∀ᶠ y in 𝓝 x, ∀ w ∈ sphere z r, ‖F (y,w) - F (x,w)‖ < ε/2 := by
    refine tube_eventually (p := fun u => ‖F u - F (x,u.2)‖ < ε/2) (isCompact_sphere _ _) ?_
    intro w hw
    have ne : H (x,w) ≠ 0 :=
      norm_pos_iff.mp (pc.trans (rim.self_of_nhds w hw))
    have cont : ContinuousAt (fun u : X × ℂ => ‖F u - F (x,u.2)‖) (x,w) :=
      ((good _ ne).sub ((af x).continuous.comp continuous_snd).continuousAt).norm
    exact cont.eventually (gt_mem_nhds (by simpa using half_pos he))
  have snd : Tendsto (fun u : X × ℂ => u.2) (𝓝 (x,z)) (𝓝 z) := continuous_snd.tendsto _
  have fst : Tendsto (fun u : X × ℂ => u.1) (𝓝 (x,z)) (𝓝 x) := continuous_fst.tendsto _
  filter_upwards [fst.eventually sm,snd.eventually (ball_mem_nhds _ pr),
    snd.eventually (Metric.tendsto_nhds.mp ((af x).continuous.tendsto z) (ε/2) (half_pos he))]
    with u hu mem small
  have bd : dist (F u) (F (x,u.2)) ≤ ε/2 := by
    rw [dist_eq_norm]
    have diff := (af u.1).sub (af x)
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball diff.diffContOnCl
      ?_ (subset_closure mem)
    rw [frontier_ball _ pr.ne']
    exact fun w hw => (hu w hw).le
  exact (dist_triangle _ (F (x,u.2)) _).trans_lt ((add_lt_add_of_le_of_lt bd small).trans_eq
    (add_halves ε))

local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)

/-- Interpolation is local in the transverse argument. A different
set of horizontal nodes may be used at every regular point. -/
theorem joint_coeff {P : X → ℂ → ℂ[X]} {A B : V → ℂ} {W : X → V} {i : V} {d : ℕ}
    (ca : Continuous A) (ab : AnalyticOnNhd ℂ B univ) (nz : B 0 ≠ 0)
    (cw : Continuous W) (deg : ∀ x z, (P x z).natDegree ≤ d)
    (an : ∀ x k, Differentiable ℂ (fun z => (P x z).coeff k))
    (eq : ∀ x (s z : ℂ), A (s • i + z • W x) = B (s • i + z • W x) * (P x z).eval s)
    (k : ℕ) : Continuous (fun u : X × ℂ => (P u.1 u.2).coeff k) := by
  classical
  have zero (u : V) : (0:ℂ) • u = 0 := zero_smul ℂ u
  have db : Differentiable ℂ B := fun z => (ab z (mem_univ _)).differentiableAt
  refine across_zeros (H := fun u => B (u.2 • W u.1)) (fun x => an x k)
    (fun x => by dsimp only; fun_prop) (fun x => by dsimp only; rw [zero]; exact nz) ?_
  intro p hp
  let T (s : ℂ) (u : X × ℂ) := s • i + u.2 • W u.1
  let S := {s : ℂ | B (T s p) ≠ 0}
  have cg : Continuous (fun s => B (T s p)) := db.continuous.comp (by unfold T; fun_prop)
  have inf : S.Infinite := infinite_of_mem_nhds 0
    (cg.continuousAt.eventually_ne (show B (T 0 p) ≠ 0 by unfold T; rw [zero,zero_add]; exact hp))
  have point (s : ℂ) (hs : s ∈ S) : ContinuousAt (fun u : X × ℂ => (P u.1 u.2).eval s) p := by
    have ct : Continuous (T s) := by unfold T; fun_prop
    have cb := (db.continuous.comp ct).continuousAt (x := p)
    refine ((ca.comp ct).continuousAt.div cb hs).congr ?_
    filter_upwards [cb.eventually_ne hs] with u hu
    change A (s • i + u.2 • W u.1) / B (T s u) = _
    rw [eq]
    exact mul_div_cancel_left₀ _ hu
  obtain ⟨D,sub,card⟩ := inf.exists_subset_card_eq (d+1)
  simp_rw [fun u : X × ℂ => coeff_samples card k (deg u.1 u.2)]
  unfold ContinuousAt
  exact tendsto_finsetSum D fun s hs => (point s (sub hs)).tendsto.mul_const
    ((Lagrange.basis D id s).coeff k)

end Matheron.Liu
