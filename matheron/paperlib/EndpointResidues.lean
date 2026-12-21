import EndpointPhase
import ThinGrid

/-! Opposite residues and the terminal contradiction on a physical
pair of segment contacts. Even a cofinal set of secondary tilts suffices.
Nothing is divided by a segment transform or by the removed factor. -/
open Set MeasureTheory Filter Matheron.Contact Matheron.Liu Matheron.DoubleTilt
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.Boundary.Endpoint
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (X →L[ℝ] ℂ)
variable {I J : Set (X × X)} {m u v c d b b' y y' : X} {p q : ℝ}

/-- The two coefficients R and T are the normalized residues β/d.
The scalar κ and the removed factor D are common to both contacts. -/
def Residues (J : Set (X × X)) (m c d b b' : X) (p q : ℝ) (w : W) : Prop :=
  ∃ D κ R T : ℂ, D * R = p * uniform b w ∧ D * T = q * uniform b' w ∧
    Tendsto (sigma J m c w) atTop (𝓝 (-κ * R)) ∧
    Tendsto (sigma J (-m) d w) atTop (𝓝 (κ * T))

theorem Residues.cancel {w : W} (h : Residues J m c d b b' p q w) (a : ℂ) :
    Tendsto (fun s => q * (a * (sigma J m c w s * uniform b' w)) +
      p * (a * (sigma J (-m) d w s * uniform b w))) atTop (𝓝 0) := by
  obtain ⟨D,κ,R,T,eq,eq',l,r⟩ := h
  have limit := (((l.mul_const (uniform b' w)).const_mul a).const_mul (q:ℂ)).add
    (((r.mul_const (uniform b w)).const_mul a).const_mul (p:ℂ))
  have vanish : (q:ℂ) * (a * (-κ * R * uniform b' w)) +
      (p:ℂ) * (a * (κ * T * uniform b w)) = 0 := by
    linear_combination a * κ * R * eq' - a * κ * T * eq
  rwa [vanish] at limit

theorem no_residues (k : IsCompact J) (cv : Convex ℝ J) (hd : Body (base J))
    (full : (interior J).Nonempty)
    (left : RodContact J m y c b) (right : RodContact J (-m) y' d b')
    (first : ⟪u,b⟫ ≠ 0) (second : ⟪u,b'⟫ ≠ 0) (pp : 0 < p) (pq : 0 < q)
    (v : X) : ¬ ∃ᶠ t : ℝ in atTop, Residues J m c d b b' p q (frequency u v t) := by
  obtain ⟨z,hz⟩ := tip first
  obtain ⟨z',hz'⟩ := tip second
  intro many
  obtain ⟨t,h,⟨l,pl,lo⟩,r,pr,hi⟩ := (many.and_eventually
    ((left.positive k cv hd full hz hz' v).and (right.positive k cv hd full hz' hz v))).exists
  rw [add_comm z' z] at hi
  let a := Complex.exp (-(frequency u v t (z+z')))
  have limit := (Complex.continuous_re.tendsto _).comp (h.cancel a)
  have bd : q*l + p*r ≤ (0:ℂ).re := by
    apply ge_of_tendsto limit
    filter_upwards [lo,hi] with s h₁ h₂
    simp only [Function.comp_apply,Complex.add_re,Complex.re_ofReal_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ pq.le) (mul_le_mul_of_nonneg_left h₂ pp.le)
  exact (add_pos (mul_pos pq pl) (mul_pos pp pr)).not_ge bd

def transverse (a : X) := a 0 • unit2 1 - a 1 • unit2 0

theorem transverse_apply (a b : X) : ⟪transverse a,b⟫ = wedge a b := by
  simp [transverse,unit2,inner_sub_left,real_inner_smul_left,wedge,mul_comm]

theorem frequency_plane (a v : X) (t : ℝ) :
    frequency (transverse a) v t a = Complex.I * (⟪v,a⟫:ℂ) := by
  change (t:ℂ) * (⟪transverse a,a⟫:ℂ) + Complex.I * (⟪v,a⟫:ℂ) = _
  rw [transverse_apply,wedge,mul_comm (a 0),sub_self,Complex.ofReal_zero,mul_zero,zero_add]

end Matheron.Boundary.Endpoint

namespace Matheron.DoubleTilt
open Matheron.Boundary Matheron.Boundary.Endpoint
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {I J : Set (X × X)} {F : Family I} {G : Family J}

private theorem contact_of_rod (j : G.idx) {b : X} (nb : b ≠ 0) (h : G.sets j = rod b) :
    RodContact J (normal j) (G.point j) (G.shift j) b := by
  obtain ⟨mem,top,uniq⟩ := G.exposed j
  exact ⟨mem,top,uniq,by rw [G.section_eq,← h]; rfl,nb⟩

/-- Only one row and two opposite columns enter the contradiction.
Areas, centre corrections and the two tilt directions are those of
the grid. The imaginary part can be chosen on any period plane. -/
theorem CentredGrid.exclude_residues (grid : CentredGrid F G)
    (k : IsCompact J) (cv : Convex ℝ J) (hd : Body (base J)) (full : (interior J).Nonempty)
    (i : F.idx) (j l : G.idx) (opp : normal l = -normal j)
    {a b d : X} (ai : F.sets i = rod a) (bj : G.sets j = rod b) (dl : G.sets l = rod d)
    (v : X) : ¬ ∃ᶠ t : ℝ in atTop,
      Residues J (normal j) (G.shift j) (G.shift l) b d
        (volume.real (F.sets i + G.sets j)) (volume.real (F.sets i + G.sets l))
        (frequency (transverse a) v t) := by
  have nonzero (x : G.idx) (r : X) (eq : G.sets x = rod r) :
      ⟪transverse a,r⟫ ≠ 0 := by
    have pos := Liu.vol_pos (grid.body i x)
    rw [ai,eq,rod_area] at pos
    rw [transverse_apply]
    intro bad
    simp [bad] at pos
  have left := nonzero j b bj
  have right := nonzero l d dl
  have hit := contact_of_rod l (by intro h; exact right (by rw [h,inner_zero_right])) dl
  rw [opp] at hit
  have front := contact_of_rod j (by intro h; exact left (by rw [h,inner_zero_right])) bj
  exact no_residues k cv hd full front hit left right
    (Liu.vol_pos (grid.body i j)) (Liu.vol_pos (grid.body i l)) v

end Matheron.DoubleTilt
