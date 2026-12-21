import ContactFields
import VolumeLevels

/-! Stability of the four physical section limits. Both factors in a
separable weight may vary with the index and the testing point. Only
their product on the body needs to approach one. -/
open Set MeasureTheory Filter Matheron.Boundary
open scoped Topology
noncomputable section
namespace Matheron.Contact.Tangential
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)

variable {J : Set (X × Y)} {A : ArcChart} {h l : ℕ → ℝ} {d : ChordSides} {G H : Field}
    {c : ℂ}

def LocalWeight (J : Set (X × Y)) (A : ArcChart) (h l : ℕ → ℝ) (G : Field) : Prop :=
  ∀ y, ∀ M > 0, ∀ ε > (0:ℝ), ∀ᶠ i in near y,
    ∃ (b : Base → ℂ) (g : Y → ℂ), Continuous b ∧ Continuous g ∧
      ∀ z ∈ box M, let T := sec4 J (A.fromEnd (l i.1) (h i.1) z)
      G i z = b z * ∫ v in T, g v ∧ ∀ v ∈ T, ‖b z*g v-1‖ ≤ ε

theorem SectionLimit.perturb (lim : SectionLimit d H c)
    (close : ∀ y, ∀ M > 0, ∀ ε > (0:ℝ), ∀ᶠ i in near y,
      IntegrableOn (G i) (box M) ∧ ∀ z ∈ box M, ‖G i z-H i z‖ ≤ ε) :
    SectionLimit d G c := by
  obtain ⟨S,reg,trace⟩ := lim
  refine ⟨S,reg,?_⟩
  intro y M pm
  obtain ⟨int,conv⟩ := trace y M pm
  refine ⟨(close y M pm 1 one_pos).mono fun _ h => h.1,Metric.tendsto_nhds.mpr ?_⟩
  intro ε pos
  have sm : ∀ᶠ δ : ℝ in 𝓝[>] 0, volume.real (box M)*δ+δ < ε := by
    have ct : Continuous (fun δ : ℝ => volume.real (box M)*δ+δ) := by fun_prop
    exact ct.continuousWithinAt.eventually (gt_mem_nhds (by simpa using pos))
  have pd : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,pδ,lt⟩ := (pd.and sm).exists
  filter_upwards [int,conv.eventually (gt_mem_nhds pδ),close y M pm δ pδ] with i hi ci gi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have hf := flat_integrable (reg.1 i.1) c M
  have hd : IntegrableOn (fun _ : Base => δ) (box M) :=
    integrableOn_const (compact_box M).measure_lt_top.ne
  calc
    _ ≤ ∫ z in box M, δ + ‖H i z - flat (S i.1) c z‖ := by
      refine setIntegral_mono_on (gi.1.sub hf).norm (hd.add (hi.sub hf).norm)
        (compact_box M).measurableSet ?_
      intro z hz
      exact (norm_sub_le_norm_sub_add_norm_sub _ (H i z) _).trans (add_le_add (gi.2 z hz) le_rfl)
    _ < ε := by
      have diff : IntegrableOn (fun z => ‖H i z - flat (S i.1) c z‖) (box M) := (hi.sub hf).norm
      rw [integral_add hd diff,setIntegral_const,smul_eq_mul]
      exact lt_trans (add_lt_add_right ci _) lt

theorem LocalWeight.limit (w : LocalWeight J A h l G) (k : IsCompact J)
    (lim : PoleLimits J A h l d) : SectionLimit d G (fibreVolume J A.p : ℂ) := by
  let P (i : Input) := A.fromEnd (l i.1) (h i.1)
  let H : Field := fun i z => ∫ _ in sec4 J (P i z), (1:ℂ)
  have old : SectionLimit d H (fibreVolume J A.p : ℂ) := by
    have eq := lim (fun _ => 1) (fun _ => 0) (fun _ => 0) continuous_const
      (fun _ => ⟨0,Eventually.of_forall fun _ => by simp⟩)
    unfold poleField baseWeight at eq
    simpa [H,P,fibreVolume,setIntegral_const,Complex.real_smul] using eq
  apply old.perturb
  intro y M pm ε pe
  let R := volume.real (Prod.snd '' J)
  have pr : 0 ≤ R := measureReal_nonneg
  let δ := ε/(R+1)
  have pd : 0 < δ := div_pos pe (by positivity)
  filter_upwards [w y M pm δ pd] with i hi
  obtain ⟨b,g,cb,cg,row⟩ := hi
  have int : IntegrableOn (fun z => ∫ v in sec4 J (P i z), g v) (box M) := by
    simpa [fibreWeight,P] using fibreWeight_integrable k cg
      (A.continuous_fromEnd (l i.1) (h i.1)).measurable MeasurableSet.univ M
  refine ⟨(int.continuousOn_mul cb.continuousOn (compact_box M)).congr ?_,?_⟩
  · filter_upwards [ae_restrict_mem (compact_box M).measurableSet] with z hz
    exact (row z hz).1.symm
  intro z hz
  let T := sec4 J (P i z)
  have kt : IsCompact T := sec4_compact k _
  have sub : T ⊆ Prod.snd '' J := fun v hv => ⟨(P i z,v),hv,rfl⟩
  have le : volume.real T ≤ R := measureReal_mono sub (k.image continuous_snd).measure_lt_top.ne
  have diff : G i z - H i z = ∫ v in T, b z*g v-1 := by
    rw [(row z hz).1,← integral_const_mul]
    exact (integral_sub ((continuous_const.mul cg).continuousOn.integrableOn_compact kt)
      (integrableOn_const kt.measure_lt_top.ne)).symm
  rw [diff]
  refine (norm_setIntegral_le_of_norm_le_const kt.measure_lt_top (C := δ) ?_).trans ?_
  · exact (row z hz).2
  exact (mul_le_mul_of_nonneg_left (le.trans (le_add_of_nonneg_right zero_le_one))
    pd.le).trans_eq (div_mul_cancel₀ _ (by positivity : R+1 ≠ 0))

end Matheron.Contact.Tangential
