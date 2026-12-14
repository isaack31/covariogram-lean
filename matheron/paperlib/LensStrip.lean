import LensLongFace
import LensMoving

open Set Metric Filter MeasureTheory
open scoped Topology Classical
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D : Set Base} {r : Base → ℝ} {n τ : RealTest}
    {a b m : Base} {K : Set ℝ} {x₀ : ℝ} {φ : ℝ × ℝ → Base}

/-- Subtract the edge value before extending by zero outside the body. -/
def stripReading (D : Set Base) (r : Base → ℝ) (c : ℝ) (φ : ℝ × ℝ → Base) (h x : ℝ) :=
  if φ (h,x) ∈ D then r (φ (h,x)) - c else 0

/-- Use a horizontal chart with one transverse line aimed at a point of
higher value. The height is the fraction of that line traversed.
Local constancy becomes uniform on every compact subinterval. -/
theorem long_strip (bdy : ConcaveOn ℝ D r)
    (axes : ∀ u v, n u = n v → τ u = τ v → u = v)
    (ha : a ∈ contacts D n) (hb : b ∈ contacts D n)
    (hm : m ∈ D) (rise : r a < r m)
    (flat : ∀ x ∈ contacts D n, r x = r a)
    (near : ∀ x ∈ contacts D n, τ x ∈ Ioo (τ a) (τ b) → LayeredAt D r n x)
    (k : IsCompact K) (conn : IsPreconnected K) (hx : x₀ ∈ K) (ct : Continuous φ)
    (row : ∀ x ∈ K, φ (0,x) ∈ contacts D n ∧ τ (φ (0,x)) ∈ Ioo (τ a) (τ b))
    (level : ∀ h x, n (φ (h,x)) = n (φ (h,x₀)))
    (ray : ∀ h, φ (h,x₀) = (1-h) • φ (0,x₀) + h • m) :
    let f := stripReading D r (r a) φ
    ∀ᶠ h in 𝓝 (0:ℝ), (∀ x ∈ K, f h x = f h x₀) ∧
      (0 ≤ h → h * (r m-r a) ≤ f h x₀) ∧ (h < 0 → f h x₀ = 0) := by
  have lower : n m < n a := by
    refine (ha.2 _ hm).lt_of_ne fun e => rise.ne ?_
    exact (flat m ⟨hm,fun _ hz => (ha.2 _ hz).trans_eq e.symm⟩).symm
  have height (h x) : n (φ (h,x)) = n a + h * (n m-n a) := by
    rw [level h x,ray h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      contact_value (row x₀ hx).1 ha]
    ring
  have loc : ∀ᶠ h in 𝓝 (0:ℝ), ∀ x ∈ K, n (φ (h,x)) ≤ n a →
      φ (h,x) ∈ D ∧ ∀ᶠ y in 𝓝 x, φ (h,y) ∈ D → r (φ (h,x)) = r (φ (h,y)) := by
    apply k.eventually_forall_of_forall_eventually
    intro x h
    obtain ⟨e,i,j⟩ := row x h
    obtain ⟨R,p,eq⟩ := near _ e ⟨i,j⟩
    have d := below_segment axes bdy.1 ha.1 rfl hb.1 (contact_value hb ha)
      hm lower (contact_value e ha) i j
    filter_upwards [(ct.tendsto (0,x)).eventually d,
      (ct.tendsto (0,x)).eventually (ball_mem_nhds _ p)] with z hz inB
    intro le
    refine ⟨hz le,?_⟩
    have v : Continuous (fun t => φ (z.1,t)) := ct.comp (continuous_const.prodMk continuous_id)
    filter_upwards [(v.tendsto z.2).eventually (isOpen_ball.mem_nhds inB)] with y hy
    intro hyD
    exact eq _ ⟨inB,hz le⟩ _ ⟨hy,hyD⟩ ((level _ _).trans (level _ _).symm)
  dsimp only
  filter_upwards [loc,gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with h at_h lt
  rcases lt_or_ge h 0 with neg|pos
  · have zero (x) : stripReading D r (r a) φ h x = 0 := by
      have out : φ (h,x) ∉ D := by
        intro hd
        have l := ha.2 _ hd
        rw [height] at l
        exact (not_lt.mpr l) (lt_add_of_pos_right _ (mul_pos_of_neg_of_neg neg (sub_neg.mpr lower)))
      simp [stripReading,out]
    exact ⟨fun x _ => (zero x).trans (zero x₀).symm,fun he => (neg.not_ge he).elim,
      fun _ => zero x₀⟩
  have depth (x) : n (φ (h,x)) ≤ n a := by
    rw [height]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos pos (sub_nonpos.mpr lower.le))
  have mem (x) (i : x ∈ K) := (at_h x i (depth x)).1
  have eq (x) (i : x ∈ K) : ∀ᶠ y in 𝓝[K] x, r (φ (h,x)) = r (φ (h,y)) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (at_h x i (depth x)).2] with y j g
    exact g (mem y j)
  refine ⟨?_,?_,fun e => (e.not_ge pos).elim⟩
  · intro x i
    have u := conn.induction₂ (fun v w => r (φ (h,v)) = r (φ (h,w))) eq
      (fun _ _ _ _ _ _ d e => d.trans e) (fun _ _ _ _ d => d.symm) i hx
    simp [stripReading,mem x i,mem x₀ hx,u]
  · intro _
    have c := bdy.2 (row x₀ hx).1.1 hm (sub_nonneg.mpr (le_of_lt lt)) pos (by ring)
    rw [flat _ (row x₀ hx).1,← ray h,smul_eq_mul,smul_eq_mul] at c
    simp [stripReading,mem x₀ hx]
    linarith only [c]

/-- With the two inner lobes in the strip and the outer ones beyond
the endpoints, the contribution of the moving ends is exactly zero.
The two coefficients can be the unbounded endpoint velocities. -/
theorem strip_cancellation {l u ρ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (reg : ContDiff ℝ 1 ρ) (supp : HasCompactSupport ρ)
    (cl : ContinuousAt l 0) (cu : ContinuousAt u 0)
    (inside : ∀ x ∈ tsupport ρ, 0 < x ∧ l 0+x ∈ interior K ∧ u 0-x ∈ interior K)
    (flat : ∀ᶠ h in 𝓝 (0:ℝ), ∀ z ∈ K, f h z = f h x₀)
    (outside : ∀ h z, z < l h ∨ u h < z → f h z = 0) :
    ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), ∀ α β : ℝ,
      (∫ x, f p.2 x * (α*(deriv ρ (x-l p.1) + deriv ρ (l p.1-x)) +
        β*(deriv ρ (x-u p.1) + deriv ρ (u p.1-x)))) = 0 := by
  have g : ∀ᶠ h in 𝓝 (0:ℝ), ∀ z ∈ interior K, f h z = f h x₀ :=
    flat.mono (fun _ e z hz => e z (interior_subset hz))
  exact (moving_lobes (q := fun h => f h x₀) supp cl cu isOpen_interior inside g outside).mono
    fun _ e => cancel_lobes e reg supp

end Matheron.Fibre.Modes.Horizontal
