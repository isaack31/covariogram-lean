import TransportTests

open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Transport

open MeasureTheory

variable {D : Set V} {r : V → ℝ} {a b : V → ℝ}

private theorem local_le (op : IsOpen D) (ca : ContinuousOn a D) (cb : ContinuousOn b D)
    (h : ∀ K ⊆ D, IsCompact K → (∫ x in K, a x) = ∫ x in K, b x)
    {x : V} (hx : x ∈ D) : a x ≤ b x := by
  by_contra! ne
  have n := (cb.continuousAt (op.mem_nhds hx)).eventually_lt
    (ca.continuousAt (op.mem_nhds hx)) ne
  obtain ⟨O,ho,k,m⟩ := mem_nhds_iff.mp
    (inter_mem (op.mem_nhds hx) (show {y | b y < a y} ∈ 𝓝 x from n))
  obtain ⟨K,c,i,w⟩ := exists_compact_subset k m
  have kd : K ⊆ D := fun _ hz => (ho (w hz)).1
  have pos (y) (hy : y ∈ K) : 0 < a y - b y := sub_pos.mpr (ho (w hy)).2
  have i₁ := (ca.mono kd).integrableOn_compact (μ := volume) c
  have i₂ := (cb.mono kd).integrableOn_compact (μ := volume) c
  have t : 0 < ∫ y in K, a y - b y := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem c.measurableSet (fun y hy => (pos y hy).le))
      (i₁.sub i₂)).mpr ?_
    have sub : K ⊆ Function.support (fun y => a y - b y) ∩ K :=
      fun y hy => ⟨(pos y hy).ne',hy⟩
    exact Measure.measure_pos_of_mem_nhds volume
      (mem_of_superset (mem_interior_iff_mem_nhds.mp i) sub)
  rw [integral_sub i₁ i₂,h K kd c,sub_self] at t
  exact lt_irrefl _ t

theorem local_eq (op : IsOpen D) (ca : ContinuousOn a D) (cb : ContinuousOn b D)
    (h : ∀ K ⊆ D, IsCompact K → (∫ x in K, a x) = ∫ x in K, b x) :
    EqOn a b D :=
  fun _ hx => le_antisymm (local_le op ca cb h hx)
    (local_le op cb ca (fun K s k => (h K s k).symm) hx)

/-- The change of variables on compact subsets recovers the signed
Jacobian and then the profile pointwise, including at a critical point. -/
theorem local_match {S : V → V} {M : V → V →L[ℝ] V}
    (op : IsOpen D) (c : ContinuousOn r D) (m : MapsTo S D D) (i : InjOn S D)
    (d : ∀ x ∈ D, HasFDerivAt S (M x) x)
    (p : ∀ x ∈ D, 0 < (M x).det) (j : ContinuousOn (fun x => (M x).det) D)
    (h : ∀ K ⊆ D, IsCompact K → volume.real K = volume.real (S '' K) ∧
      (∫ x in K, r x) = ∫ x in S '' K, r x) :
    ∀ x ∈ D, (M x).det = 1 ∧ r (S x) = r x := by
  let : (volume : Measure V).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have sub (K : Set V) (kd : K ⊆ D) (k : IsCompact K) (f : V → ℝ) :
      (∫ x in S '' K, f x) = ∫ x in K, (M x).det * f (S x) := by
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume k.measurableSet
      (fun x hx => (d x (kd hx)).hasFDerivWithinAt) (i.mono kd)]
    exact setIntegral_congr_fun k.measurableSet (fun x hx => by
      rw [abs_of_pos (p x (kd hx)), smul_eq_mul])
  have unit : EqOn (fun x => (M x).det) (fun _ => 1) D := by
    refine local_eq op j continuousOn_const fun K kd k => ?_
    have w := sub K kd k (fun _ => 1)
    simpa [setIntegral_const, (h K kd k).1] using w.symm
  have cs : ContinuousOn S D := fun x hx => (d x hx).continuousAt.continuousWithinAt
  have level : EqOn (r ∘ S) r D := by
    refine local_eq op (c.comp cs m) c fun K kd k => ?_
    rw [(h K kd k).2, sub K kd k r]
    exact setIntegral_congr_fun k.measurableSet fun x hx => by
      simp only [Function.comp_apply, show (M x).det = 1 from unit (kd hx), one_mul]
  exact fun _ hx => ⟨unit hx,level hx⟩

end Matheron.Transport
