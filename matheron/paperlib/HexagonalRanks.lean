import TailTransport

/-! A rank exchange at each transverse double point in the sector
of the affine regular hexagon permutes the endpoint labels. -/
namespace Matheron.DoubleTilt

variable {α : Type*} {c d : ℕ → α} {N : ℕ}

/-- The doublet with labels at indices 2j+1 and 2j+2 passes through
j crossings. These are precisely the changes of order in the sector. -/
def Exchanges (c d : ℕ → α) (N : ℕ) :=
  ∀ j ≥ N, (c (2*j+1),c (2*j+2)) =
    if j % 2 = 0 then (d (2*j+1),d (2*j+2)) else (d (2*j+2),d (2*j+1))

private theorem period_tail (h : ∀ q ≥ N, c q = c (q+2))
    {m : ℕ} (hm : N ≤ m) (e : c m = c (m+1)) :
    ∀ q ≥ m, c q = c m := by
  intro q hq
  have pair : c q = c m ∧ c (q+1) = c m := by
    induction q, hq using Nat.le_induction with
    | base => exact ⟨rfl,e.symm⟩
    | succ k le ih => exact ⟨ih.2,(h k (hm.trans le)).symm.trans ih.1⟩
  exact pair.1

theorem Exchanges.uniform (e : Exchanges c d N)
    (a : ∀ q ≥ N, c q = c (q+2)) (b : ∀ q ≥ N, d q = d (q+2)) :
    ∃ m, ∀ q ≥ m, c q = c m ∧ d q = c m := by
  let j := 2*N
  let m := 2*j+1
  have hm : N ≤ m := by unfold m j; omega
  have p := e j (by unfold j; omega)
  have q := e (j+1) (by unfold j; omega)
  rw [ite_eq_left (show j % 2 = 0 by unfold j; omega),Prod.mk.injEq] at p
  rw [ite_eq_right (show (j+1) % 2 ≠ 0 by unfold j; omega),Prod.mk.injEq] at q
  change c m = d m ∧ c (m+1) = d (m+1) at p
  have x : c (m+2) = d (m+1+2) := by
    rw [show m+2 = 2*(j+1)+1 by unfold m; omega,
        show m+1+2 = 2*(j+1)+2 by unfold m; omega]
    exact q.1
  have cross := (a m hm).trans (x.trans (b (m+1) (by omega)).symm)
  refine ⟨m,fun n hn => ⟨period_tail a hm (cross.trans p.2.symm) n hn,?_⟩⟩
  exact (period_tail b hm (p.1.symm.trans cross) n hn).trans p.1.symm

theorem Exchanges.of_turns {Γ : Type*} [AddCommGroup Γ] {X : Γ}
    (nx : X ≠ 0) (two : X + X = 0) (e : Exchanges c d N)
    (a : Turns X X c 2 N) (b : Turns X X d 2 N) : UniformTail c := by
  obtain ⟨m,t⟩ := e.uniform (a.period_two nx two) (b.period_two nx two)
  exact ⟨m,fun q hq => (t q hq).1⟩

end Matheron.DoubleTilt
