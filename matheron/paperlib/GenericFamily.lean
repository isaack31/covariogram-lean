import RealSlice

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => E →L[ℝ] ℂ

/-- At each point, membership holds off a local holomorphic zero set
whose defining germ is nonzero. -/
def OffZeros (s : Set V) : Prop :=
  ∀ x : V, ∃ f : V → ℂ, AnalyticAt ℂ f x ∧ (∃ᶠ y in 𝓝 x, f y ≠ 0) ∧
    ∀ᶠ y in 𝓝 x, f y ≠ 0 → y ∈ s

theorem OffZeros.dense_interior {s : Set V} (h : OffZeros s) : Dense (interior s) := by
  intro x
  obtain ⟨f,hf,ne,m⟩ := h x
  apply mem_closure_iff_frequently.mpr
  refine (ne.and_eventually (hf.eventually_analyticAt.and (eventually_eventually_nhds.mpr m))).mono ?_
  rintro y ⟨ny,ay,my⟩
  exact mem_interior_iff_mem_nhds.mpr ((ay.continuousAt.eventually_ne ny).mp my)

def realSlice : Set V :=
  {v | bar v = v}

theorem OffZeros.dense_real {s : Set V} (h : OffZeros s) :
    Dense ((Subtype.val : realSlice (E := E) → V) ⁻¹' interior s) := by
  intro x
  obtain ⟨f,hf,ne,m⟩ := h x
  apply mem_closure_iff_frequently.mpr
  have nr : ∃ᶠ y : realSlice (E := E) in 𝓝 x, f y ≠ 0 := by
    intro hn
    have H := (eventually_nhds_subtype_iff (realSlice (E := E)) x (fun y => f y = 0)).mp
      (hn.mono fun _ hy => not_not.mp hy)
    exact ne ((real_slice_identity x.property hf (eventually_nhdsWithin_iff.mp H)).mono
      fun _ hy => not_not.mpr hy)
  have e := continuous_subtype_val.continuousAt.eventually
    (hf.eventually_analyticAt.and (eventually_eventually_nhds.mpr m))
  refine (nr.and_eventually e).mono ?_
  rintro y ⟨ny,ay,my⟩
  exact mem_interior_iff_mem_nhds.mpr ((ay.continuousAt.eventually_ne ny).mp my)

variable [FiniteDimensional ℝ E]

theorem generic_of_offZeros {s : ℕ → Set V} (hs : ∀ n, OffZeros (s n)) :
    ∃ S : Set V, Generic S ∧ S ⊆ ⋂ n, s n := by
  let J : V ≃ₜ V := {
    toFun := bar
    invFun := bar
    left_inv := fun v => by ext1 u; simp [bar_apply]
    right_inv := fun v => by ext1 u; simp [bar_apply]
    continuous_toFun := bar_continuous
    continuous_invFun := bar_continuous }
  let U := fun n => interior (s n)
  let S := ⋂ n, U n ∩ J ⁻¹' U n
  have D (n) : Dense (U n) := (hs n).dense_interior
  have O (n) : IsOpen (U n) := isOpen_interior
  have d : Dense S := dense_iInter_of_isOpen
    (fun n => (O n).inter ((O n).preimage J.continuous))
    (fun n => (D n).inter_of_isOpen_left ((D n).preimage J.isOpenMap) (O n))
  refine ⟨S, ⟨d, ?_, ?_⟩, fun x hx => mem_iInter.mpr fun n =>
    interior_subset (mem_iInter.mp hx n).1⟩
  · intro x hx
    apply mem_iInter.mpr
    intro n
    have e : bar (bar x) = x := by ext1 u; simp [bar_apply]
    exact ⟨(mem_iInter.mp hx n).2, show bar (bar x) ∈ U n by
      rw [e]; exact (mem_iInter.mp hx n).1⟩
  · intro u hu
    have closed : IsClosed (realSlice (E := E)) := isClosed_eq (bar_continuous (E := E)) continuous_id
    let : CompleteSpace (realSlice (E := E)) := closed.completeSpace_coe
    have dr := dense_iInter_of_isOpen (fun n => (O n).preimage
      (continuous_subtype_val (p := fun v => v ∈ realSlice (E := E)))) (fun n => (hs n).dense_real)
    have fr := mem_closure_iff_frequently.mp (dr (⟨u,hu⟩ : realSlice (E := E)))
    have tc : Tendsto (Subtype.val : realSlice (E := E) → V) (𝓝 ⟨u,hu⟩) (𝓝 u) :=
      continuous_subtype_val.continuousAt
    apply mem_closure_iff_frequently.mpr
    apply tc.frequently
    refine fr.mono fun x hx => ⟨mem_iInter.mpr fun n => ?_, x.property⟩
    have a : x.val ∈ U n := mem_iInter.mp hx n
    exact ⟨a, show bar x.val ∈ U n by rw [show bar x.val = x.val from x.property]; exact a⟩

theorem dense_smul_of_offZeros {s : ℕ → Set V} (hs : ∀ n, OffZeros (s n))
    {t : ℂ} (ht : t ≠ 0) : Dense ((⋂ n, s n) ∩ (fun v => t • v) ⁻¹' (⋂ n, s n)) := by
  let e : V ≃ₜ V := Homeomorph.smulOfNeZero t ht
  have d : Dense (⋂ n, interior (s n) ∩ e ⁻¹' interior (s n)) := by
    refine dense_iInter_of_isOpen
      (fun _ => isOpen_interior.inter (isOpen_interior.preimage e.continuous)) ?_
    exact fun n => (hs n).dense_interior.inter_of_isOpen_left
      ((hs n).dense_interior.preimage e.isOpenMap) isOpen_interior
  apply d.mono
  intro x hx
  have a (n : ℕ) : x ∈ interior (s n) ∩ e ⁻¹' interior (s n) := mem_iInter.mp hx n
  exact ⟨mem_iInter.mpr fun n => interior_subset (a n).1,
    mem_iInter.mpr fun n => interior_subset (a n).2⟩

end Matheron.Liu
