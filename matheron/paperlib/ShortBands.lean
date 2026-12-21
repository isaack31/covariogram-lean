import BandControl
import AngularCount

/-! Charge short groups injectively to failures of the two radius
tests. The exceptional code is reserved for a single long group. -/
open MeasureTheory Set Metric
noncomputable section
namespace Matheron.Contact

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [IsFiniteMeasure μ]

def RadiusTrack.failure {x : X} (T : RadiusTrack μ x) (K V : ℝ) (i : ℤ) : Prop :=
  (∃ U : ℝ, 2 ≤ U ∧ K*U^8*T.l (i+1/2) < μ.real (ball x (U*T.r (i+1/2)))) ∨
    μ.real (ball x (T.r (i+1/2)/V)) < T.l (i+1/2) / (K*V^8)

def Charged {α : Type} (μ : Measure X) (K V : ℝ) (x : X) (j : ℕ) (S : Set α) : Prop :=
  ∃ (T : RadiusTrack μ x) (code : α → Option ℤ), InjOn code S ∧
    ∀ b ∈ S, ∀ i, code b = some i → T.index (i+1/2) ≤ (j:ℝ)+1 ∧ T.failure K V i

theorem charged_card {α : Type} {K V : ℝ} (hk : Real.exp 1 ≤ K) (hv : 2 ≤ V) :
    ∃ c : ℕ, 0 < c ∧ ∀ (x : X) (j : ℕ) (S : Set α), Charged μ K V x j S →
      ∃ U : Finset α, U.card ≤ c*(j+1) ∧ S ⊆ ↑U := by
  classical
  let B := 4 * Real.log (μ.real univ) + 2 * Real.log (V*(K*V^8))
  obtain ⟨c,hc⟩ := exists_nat_gt (5 + |B|)
  have big : (5:ℝ) ≤ c := by linarith only [hc,abs_nonneg B]
  have pos : 0 < c := by exact_mod_cast (show (0:ℝ) < c by linarith only [big])
  refine ⟨c,pos,?_⟩
  rintro x j S ⟨T,code,inj,charge⟩
  let I := {i : ℤ | some i ∈ code '' S}
  have pay (i : ℤ) (hi : i ∈ I) : T.index (i+1/2) ≤ (j:ℝ)+1 ∧ T.failure K V i := by
    obtain ⟨b,hb,h⟩ := hi
    exact charge b hb i h
  have bound (F : Finset ℤ) (sub : (F : Set ℤ) ⊆ I) : F.card + 1 ≤ c*(j+1) := by
    rcases F.eq_empty_or_nonempty with h | ⟨i,hi⟩
    · rw [h,Finset.card_empty]
      exact Nat.succ_le_of_lt (Nat.mul_pos pos (Nat.succ_pos j))
    have h := T.reduced_count F hk hv
      ((T.floor_bound _).trans (pay i (sub hi)).1)
      (fun a ha => (pay a (sub ha)).1) (fun a ha => (pay a (sub ha)).2)
    have k : B + 5 ≤ (c:ℝ) := by linarith only [hc,le_abs_self B]
    have m := mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α := ℝ) j)
    have q : (F.card : ℝ) + 1 ≤ (c:ℝ) * ((j:ℝ)+1) := by
      unfold B at k
      linarith only [h,k,m,Nat.cast_nonneg (α := ℝ) j]
    exact_mod_cast q
  have fin : I.Finite := by
    by_contra inf
    obtain ⟨F,sub,e⟩ := Set.Infinite.exists_subset_card_eq inf (c*(j+1))
    have h := bound F sub
    omega
  let U := insert none (fin.toFinset.image some)
  have covers : code '' S ⊆ ↑U := by
    rintro (_|i) h
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨i,fin.mem_toFinset.mpr h,rfl⟩)
  have fs : S.Finite := Set.Finite.of_finite_image (U.finite_toSet.subset covers) inj
  refine ⟨fs.toFinset,?_,fs.coe_toFinset.symm.subset⟩
  rw [← Finset.card_image_of_injOn (f := code) (by rwa [fs.coe_toFinset])]
  have sub : fs.toFinset.image code ⊆ U := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact covers ⟨a,fs.mem_toFinset.mp ha,rfl⟩
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans
    ((Nat.add_le_add_right Finset.card_image_le 1).trans (bound _ fin.coe_toFinset.subset)))

theorem schedule_of_charges {N : ℂ → ℝ → ℝ} {ν : Measure ℂ} {ε C ρ K V : ℝ}
    (loc : ℂ → X) (hk : Real.exp 1 ≤ K) (hv : 2 ≤ V)
    (h : ScheduleWith N ν ε C ρ (fun x => Charged μ K V (loc x))) :
    ∃ c : ℕ, 0 < c ∧ BandSchedule N ν ε c C ρ := by
  obtain ⟨c,hc,small⟩ := charged_card (α := Band N ε) (μ := μ) hk hv
  refine ⟨c,hc,fun J => ?_⟩
  obtain ⟨a,G,cover,major⟩ := h J
  refine ⟨a,G,?_,major⟩
  filter_upwards [cover] with x hx
  exact ⟨hx.1,fun j hj => small (loc x) j _ (hx.2 j hj)⟩

end Matheron.Contact
