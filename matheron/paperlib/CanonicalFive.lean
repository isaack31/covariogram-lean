import SignedCap

/-! Split the tangential coordinate from four transverse coordinates
without changing Lebesgue measure. -/
open MeasureTheory
noncomputable section
namespace Matheron.Contact.Tangential
local notation "Y" => EuclideanSpace ℝ (Fin 4)

def packFive (p : ℝ × Y) : Five :=
  WithLp.toLp 2 (@Fin.insertNth 4 (fun _ => ℝ) 0 p.1 (WithLp.ofLp p.2))

@[simp] theorem packFive_zero (p : ℝ × Y) : packFive p 0 = p.1 :=
  Fin.insertNth_apply_same (α := fun _ : Fin 5 => ℝ) 0 p.1 (WithLp.ofLp p.2)

@[simp] theorem packFive_succ (p : ℝ × Y) (j : Fin 4) : packFive p j.succ = p.2 j := by
  change (@Fin.insertNth 4 (fun _ => ℝ) 0 p.1 (WithLp.ofLp p.2)) j.succ = p.2 j
  simp [Fin.insertNth_zero']

theorem packFive_preserving : MeasurePreserving packFive := by
  have p := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_ofLp (Fin 4))
  have q := (volume_preserving_piFinSuccAbove (n := 4) (fun _ => ℝ) 0).symm _
  exact (PiLp.volume_preserving_toLp (Fin 5)).comp (q.comp p)

end Matheron.Contact.Tangential
