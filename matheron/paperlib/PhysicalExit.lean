import PhysicalPair
import ExitIdentity

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Surface
variable {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}
local notation "V" => EuclideanSpace ℝ (Fin n)


open Exit

/-- Exit integrals for both signs of the displacement, counted with
multiplicity when both translated points leave the body. -/
def exits (K : Set V) (a : V) (f : V → ℝ) :=
  (∫ x in K ∩ {y | y-a ∉ K}, f x) + ∫ x in K ∩ {y | y+a ∉ K}, f x

theorem exits_eq (hK : Body K) (a : V) {f : V → ℝ} (m : MemLp f 2 (volume.restrict K)) :
    exits K a f = ∫ x in K, test K a x * f x := by
  classical
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.compact.measure_lt_top.ne
  have i := m.integrable (by norm_num)
  have s : MeasurableSet {y | y-a ∉ K} :=
    (measurable_id.sub_const a) hK.compact.measurableSet.compl
  have t : MeasurableSet {y | y+a ∉ K} :=
    (measurable_id.add_const a) hK.compact.measurableSet.compl
  unfold exits
  rw [← setIntegral_indicator s, ← setIntegral_indicator t,
    ← integral_add (i.indicator s) (i.indicator t)]
  apply setIntegral_congr_fun hK.compact.measurableSet
  intro x hx
  dsimp only
  rw [test_exit a x hx]
  by_cases h : x-a ∈ K <;> by_cases k : x+a ∈ K <;> simp [h,k,add_mul]

private theorem field_exit {A B : C(V,ℝ)} {p q : V → V → ℝ} {D : C(V,V)}
    (hK : Body K) (hL : Body L) (F : PhysicalField K p D)
    (h : ShiftFamily K A B p) (g : ShiftFamily L A (reflect B) q)
    (wgt : WeightIdentity K L p q) (a : V) (i : Fin n)
    (e : ∀ w, energy a (K.indicator (p w)) = energy a (L.indicator (Tilt w))) :
    exits K a (F.X i) = exits L a (fun x => x i) := by
  let v : V := EuclideanSpace.single i 1
  obtain ⟨s,t,conv⟩ := F.weak i
  have eq := tendsto_nhds_unique (conv _ (test_mem hK a))
    ((Exit.identity hK hL h g wgt a v e).comp t)
  have m : MemLp (fun x : V => x i) 2 (volume.restrict L) := by
    have c : Continuous (fun x : V => x i) := by fun_prop
    exact (memLp_two_iff_integrable_sq c.aestronglyMeasurable).mpr
      ((c.pow 2).continuousOn.integrableOn_compact hL.compact)
  rw [exits_eq hK a (Lp.memLp _), exits_eq hL a m]
  simpa [v,EuclideanSpace.inner_single_left] using eq

/-- The exit identity of Section 2 for both fields at every displacement. -/
theorem PhysicalPair.exits (F : PhysicalPair K L) (hK : Body K) (hL : Body L)
    (a : V) (i : Fin n) :
    exits K a (F.left.X i) = exits L a (fun x => x i) ∧
    exits L a (F.right.X i) = exits K a (fun x => x i) := by
  obtain ⟨α,β,k,l,_,_,herm⟩ := F.spectra
  have first : ShiftFamily K F.A (reflect (reflect F.B)) F.p := by
    rw [show reflect (reflect F.B) = F.B by ext x; simp]
    exact F.first
  have k' : FourierFamily K α (reverseFactor (reverseFactor β)) F.p := by
    rw [show reverseFactor (reverseFactor β) = β by funext x y; simp [reverseFactor]]
    exact k
  have sym : ∀ x y, reverseFactor β (-x) y = starRingEnd ℂ (reverseFactor β x y) := by
    intro x y
    exact herm (-x) (-y)
  exact ⟨field_exit hK hL F.left F.first F.second F.weight a i
    (energy_shifts hK hL k l herm a), field_exit hL hK F.right F.second first F.weight.symm a i
    (energy_shifts hL hK l k' sym a)⟩

end Matheron.Surface
