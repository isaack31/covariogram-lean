import FibreDeficit
import TangentRows

/-! A practical section criterion in the 2+4 chart. A slowly varying
factor in the base is allowed, uniformly on each bounded box. -/
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Tangential
variable {ι : Type*} {l : Filter ι} {G U : ι → Density} {S : ι → Set Base} {c : ℂ}

private theorem product_error {M : ℝ} {D : Set Base} {u g : Density} {δ : ℝ}
    (mc : MeasurableSet D) (ig : IntegrableOn g (box M)) (cu : Continuous u)
    (small : ∀ z ∈ box M, ‖u z - 1‖ ≤ δ) (hd : δ ≤ 1) (c : ℂ) :
    (∫ z in box M, ‖u z * g z - flat D c z‖) ≤
      2 * (∫ z in box M, ‖g z - flat D c z‖) + volume.real (box M)*(δ*‖c‖) := by
  have v := flat_integrable mc c M
  have j : IntegrableOn (fun z => ‖g z - flat D c z‖) (box M) := (ig.sub v).norm
  have k : IntegrableOn (fun _ => δ*‖c‖) (box M) :=
    integrableOn_const (compact_box M).measure_lt_top.ne
  calc
    _ ≤ ∫ z in box M, 2 * ‖g z-flat D c z‖ + δ*‖c‖ := by
      apply setIntegral_mono_on ((ig.continuousOn_mul cu.continuousOn (compact_box M)).sub v).norm
        ((j.const_mul 2).add k) (compact_box M).measurableSet
      intro z hz
      have h := small z hz
      have b : ‖u z‖ ≤ 2 := by
        have e := norm_add_le (u z-1) 1
        rw [sub_add_cancel,norm_one] at e
        linarith
      have m : ‖flat D c z‖ ≤ ‖c‖ := by
        by_cases q : z ∈ D <;> simp [flat,q]
      change ‖u z*g z-flat D c z‖ ≤ 2*‖g z-flat D c z‖ + δ*‖c‖
      rw [show u z*g z-flat D c z = u z*(g z-flat D c z)+(u z-1)*flat D c z by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right b (norm_nonneg _))
        (mul_le_mul h m (norm_nonneg _) ((norm_nonneg _).trans h))
    _ = _ := by rw [integral_add (j.const_mul _) k,integral_const_mul,setIntegral_const,smul_eq_mul]

theorem TraceAt.mul (h : TraceAt l G S c) (ms : ∀ i, MeasurableSet (S i))
    (cu : ∀ i, Continuous (U i))
    (small : ∀ M > 0, ∀ δ > 0, ∀ᶠ i in l, ∀ z ∈ box M, ‖U i z - 1‖ ≤ δ) :
    TraceAt l (fun i z => U i z * G i z) S c := by
  intro M hm
  obtain ⟨int,lim⟩ := h M hm
  refine ⟨int.mono (fun i hi => hi.continuousOn_mul (cu i).continuousOn (compact_box M)),?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have sm : ∀ᶠ δ : ℝ in 𝓝[>] 0, 2*δ + volume.real (box M)*(δ*‖c‖) < ε := by
    have ct : Continuous (fun δ : ℝ => 2*δ + volume.real (box M)*(δ*‖c‖)) := by fun_prop
    exact ct.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hε))
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,⟨pd,le⟩,e⟩ := ((pos.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))).and sm).exists
  filter_upwards [int,lim.eventually (gt_mem_nhds pd),small M hm δ pd] with i hi lt hs
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  refine (product_error (ms i) hi (cu i) hs (le_of_lt le) c).trans_lt ?_
  exact lt_trans (add_lt_add_left (mul_lt_mul_of_pos_left lt (by norm_num : (0:ℝ) < 2)) _) e

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)

def projection (K : Set (X × Y)) (P : ℕ → Base → X) (j : ℕ) :=
  P j ⁻¹' (Prod.fst '' K)

/-- These are actual four-dimensional section integrals. The deficit in
the assumption has a sign and is integrated before it is bounded. -/
theorem SectionLimit.of_fibres {K : Set (X × Y)} (k : IsCompact K) (x : X)
    {g : Y → ℂ} (cg : Continuous g) {P : ℕ → Base → X} (mp : ∀ j, Measurable (P j))
    {d : ChordSides} (chords : RegionLimit (projection K P) d)
    (nearby : ∀ M > 0, ∀ V ∈ 𝓝 x, ∀ᶠ j in atTop, ∀ z ∈ box M ∩ projection K P j, P j z ∈ V)
    (low : ∀ M > 0, ∀ δ > 0, ∀ᶠ j in atTop, deficit K x (P j) M (projection K P j) ≤ δ)
    {u : Field} (cu : ∀ i, Continuous (u i))
    (small : ∀ y, ∀ M > 0, ∀ δ > 0, ∀ᶠ i in near y, ∀ z ∈ box M, ‖u i z - 1‖ ≤ δ) :
    SectionLimit d (fun i z => u i z * ∫ w in sec4 K (P i.1 z), g w)
      (∫ w in sec4 K x, g w) := by
  refine ⟨projection K P,chords,fun y => ?_⟩
  have j : Tendsto Prod.fst (near y) atTop := tendsto_fst
  have h := trace_of_deficit (l := near y) (P := fun i => P i.1)
    (D := fun i => projection K P i.1) k x cg (fun i => mp i.1) (fun i => chords.1 i.1)
    (fun M hm V hv => j.eventually (nearby M hm V hv))
    (fun M hm δ hd => j.eventually (low M hm δ hd))
  have e (i : Input) : fibreWeight K g (P i.1) (projection K P i.1) =
      fun z => ∫ w in sec4 K (P i.1 z), g w := by
    ext1 z
    by_cases hz : z ∈ projection K P i.1
    · exact indicator_of_mem hz _
    have empty : sec4 K (P i.1 z) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun w hw => hz ⟨(P i.1 z,w),hw,rfl⟩
    rw [fibreWeight,indicator_of_notMem hz,empty,setIntegral_empty]
  simp_rw [e] at h
  exact h.mul (fun i => chords.1 i.1) cu (small y)

end Matheron.Contact.Tangential
