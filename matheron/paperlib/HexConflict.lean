import HexAllocation
import HexMiddleMirror
import MirrorExchange
import HexDisk
import HexTail

/-! If the odd and even normal levels belonged to opposite
factors, the reflection would make the even levels on the next
normal alternate. Two-step propagation precludes this. -/
open Set Filter Metric Matheron.Liu
open scoped Real Pointwise Topology
noncomputable section
namespace Matheron.DoubleTilt.Turn

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "V" => (X →L[ℝ] ℂ)
variable {S : Set X} {e : X ≃L[ℝ] (ℝ × ℝ)} {u v : X} {s : ℕ → ℂ}
  {F G : V → ℂ} {r : ℝ} {j : ℕ}

private theorem first_layer (u v : X) (F : V → ℂ) (j : ℕ) :
    layer u v F j (-1) = fun z : ℂ => radialValue F v ((2*j*π+z)/π) := by
  funext z
  have eq := layer_eq F u v j (-1) z
  have d : dir u v (-1) = v := by
    unfold dir
    norm_num
  rwa [d,Complex.ofReal_neg,Complex.ofReal_one] at eq

private theorem next_layer (u v : X) (F : V → ℂ) (j : ℕ) (z : ℂ) :
    layer u v F j 1 z =
      slice ((1/2:ℝ) • u + (1/2:ℝ) • v) F (2*j) z := by
  have eq := layer_eq F u v j 1 z
  have d : dir u v 1 = (1/2:ℝ) • u + (1/2:ℝ) • v := by
    unfold dir
    norm_num
  rw [d,Complex.ofReal_one] at eq
  simpa only [slice,Nat.cast_mul,Nat.cast_ofNat] using eq

private theorem alternate (f : SideFrame S e u v) (body : Body S) (sym : -S = S)
    (shape : e '' S = hex) (lim : SideLimit S u v s)
    (df : AnalyticOnNhd ℂ F univ) (dg : AnalyticOnNhd ℂ G univ)
    (fact : ∀ t, exponentialTransform S t = F t * G t)
    (hr : 0 < r) (small : r < π / 2)
    (odd : ∀ᶠ i in atTop, Clean v F (2*i+1) r)
    (even : ∀ᶠ i in atTop, Clean v G (2*i) r) :
    ∀ᶠ i in atTop,
      (Odd i → ¬ Clean ((1/2:ℝ) • u + (1/2:ℝ) • v) F (2*i) r) ∧
      (Even i → ¬ Clean ((1/2:ℝ) • u + (1/2:ℝ) • v) G (2*i) r) := by
  obtain ⟨_,_,chords⟩ := chord_zeros body sym
  have real (z : ℂ) (hit : radialValue F v z = 0) : (z.re:ℂ) = z := by
    apply (chords v f.one).1
    unfold radialValue at *
    rw [fact,hit,zero_mul]
  obtain ⟨N,high⟩ := eventually_atTop.mp
    (((odd.and even).and (clean_count lim df dg fact hr small)).and (radial_gaps lim fact hr small))
  refine eventually_atTop.mpr ⟨N+1,fun j hj => ?_⟩
  have pj : 0 < j := by omega
  have left : Clean v F (2*j-1) r := by
    rw [show 2*j-1 = 2*(j-1)+1 by omega]
    exact (high _ (by omega)).1.1.1
  obtain ⟨a,b⟩ := (high j (by omega)).1.1
  obtain ⟨one,z,hz,hit⟩ := (high (2*j) (by omega)).1.2 b
  unfold slice at one hit
  simp only [Nat.cast_mul,Nat.cast_ofNat] at one hit
  have total : count (layer u v F j (-1)) π = 1 := by
    rw [first_layer]
    exact disk_count pj hr small df real left a (fun n hn => (high n (by omega)).2) one
  have middle := f.mirror body sym shape j pj
  have switch := middle.exchange (layer_diff u v j df) (layer_diff u v j dg)
    (fun b z => fact _) total (ball_subset_ball (show r ≤ π by linarith) hz)
    (by rw [first_layer]; exact hit)
  rw [next_layer,next_layer] at switch
  exact ⟨fun h clear => clear z (ball_subset_closedBall hz) (switch.1 h),
    fun h clear => clear z (ball_subset_closedBall hz) (switch.2 h)⟩

theorem no_alternation (f : SideFrame S e u v) (body : Body S) (sym : -S = S)
    (shape : e '' S = hex) (lim : SideLimit S u v s)
    (df : AnalyticOnNhd ℂ F univ) (dg : AnalyticOnNhd ℂ G univ)
    (fact : ∀ t, exponentialTransform S t = F t * G t)
    (hr : 0 < r) (small : r < π / 2)
    (odd : ∀ᶠ i in atTop, Clean v F (2*i+1) r)
    (even : ∀ᶠ i in atTop, Clean v G (2*i) r)
    (other : (∀ᶠ i in atTop, Clean ((1/2:ℝ) • u + (1/2:ℝ) • v) F (2*i) r) ∨
      (∀ᶠ i in atTop, Clean ((1/2:ℝ) • u + (1/2:ℝ) • v) G (2*i) r)) : False := by
  have flip := alternate f body sym shape lim df dg fact hr small odd even
  rcases other with x|y
  · obtain ⟨N,h⟩ := eventually_atTop.mp (flip.and x)
    obtain ⟨a,b⟩ := h (2*N+1) (by omega)
    exact a.1 ⟨N,rfl⟩ b
  obtain ⟨N,h⟩ := eventually_atTop.mp (flip.and y)
  obtain ⟨a,b⟩ := h (2*N) (by omega)
  exact a.2 ⟨N,by omega⟩ b

end Matheron.DoubleTilt.Turn
