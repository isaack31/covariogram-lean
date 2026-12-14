import TransportPlane
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Transport

/-- Strict supporting planes and a nonsingular negative Hessian on the open base. -/
structure Cap (D : Set V) (r : V → ℝ) where
  domain : IsOpen D
  convex : Convex ℝ D
  g : V → Form
  H : V → V ≃L[ℝ] Form
  dr : ∀ x ∈ D, HasFDerivAt r (g x) x
  dg : ∀ x ∈ D, HasStrictFDerivAt g (H x : V →L[ℝ] Form) x
  support : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → r y < r x + g x (y - x)
  symm : ∀ x ∈ D, ∀ v w, H x v w = H x w v
  neg : ∀ x ∈ D, ∀ v, v ≠ 0 → H x v v < 0

variable {D : Set V} {r : V → ℝ} (C : Cap D r)
namespace Cap

theorem inj : InjOn C.g D := by
  intro x hx y hy e
  by_contra n
  have a := C.support x hx y hy n
  have b := C.support y hy x hx (Ne.symm n)
  rw [e, map_sub] at a
  rw [map_sub] at b
  linarith

include C in
private theorem ray {x y z : V} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (xy : y ≠ x) (xz : z ≠ x) (a : r y = r x) (b : r z = r x)
    (line : area (y-x) (z-x) = 0) : y = z := by
  by_contra ne
  obtain ⟨t, ht⟩ := collinear (sub_ne_zero.mpr xy) line
  have at_x := C.support x hx y hy (Ne.symm xy)
  have at_z := C.support x hx z hz (Ne.symm xz)
  rw [ht, map_smul, smul_eq_mul] at at_z
  have pos : 0 < t := pos_of_mul_pos_left (by linarith : 0 < t * C.g x (y-x)) (by linarith)
  have s (p : V) : C.g p z - C.g p x = t * (C.g p y - C.g p x) := by
    simpa only [map_sub, map_smul, smul_eq_mul] using congrArg (C.g p) ht
  have upper := C.support y hy z hz ne
  have lower := C.support z hz y hy (Ne.symm ne)
  have ay := C.support y hy x hx xy
  have az := C.support z hz x hx xz
  simp only [map_sub] at upper lower ay az
  have st : C.g z y < C.g z x := by
    by_contra! h
    linarith [s z, mul_nonneg pos.le (sub_nonneg.mpr h)]
  rcases le_total 1 t with h|h
  · nlinarith [s y]
  · nlinarith [s z]

variable {U : Type} [TopologicalSpace U] [PreconnectedSpace U] [Nonempty U]
    [InvolutiveNeg U] [ContinuousNeg U]

theorem coincidence {x : V} (hx : x ∈ D) (Y : U → V) (c : Continuous Y)
    (m : ∀ u, Y u ∈ D) (e : ∀ u, r (Y u) = r x)
    (move : ∀ u, Y u = x → C.g x = 0) :
    ∃ u, Y u = Y (-u) := by
  obtain ⟨u⟩ := ‹Nonempty U›
  by_cases h : C.g x = 0
  · have f (v : U) : Y v = x := by
      by_contra ne
      have a := C.support x hx _ (m v) (Ne.symm ne)
      simp [h, e] at a
    exact ⟨u, (f u).trans (f (-u)).symm⟩
  let F (v : U) := area (Y v - x) (Y (-v) - x)
  have cont : Continuous F := by unfold F area; fun_prop
  have odd (v : U) : F (-v) = -F v := by simp [F,area]; ring
  have zero : ∃ v, F v = 0 := by
    have ivt (v : U) (hv : F v ≤ 0) : ∃ w, F w = 0 := by
      obtain ⟨w,_,hw⟩ := isPreconnected_univ.intermediate_value
        (mem_univ v) (mem_univ (-v)) cont.continuousOn ⟨hv,by rw [odd]; linarith⟩
      exact ⟨w,hw⟩
    exact (le_total (F u) 0).elim (ivt u) (fun l => ivt (-u) (by rw [odd]; linarith))
  obtain ⟨v,hv⟩ := zero
  exact ⟨v, C.ray hx (m _) (m _) (fun q => h (move _ q)) (fun q => h (move _ q))
    (e _) (e _) hv⟩

end Cap
end Matheron.Transport
