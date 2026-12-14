import BoundaryLevels
import IrreducibleSix

open Set Module MeasureTheory
open scoped Pointwise ENNReal
noncomputable section
namespace Matheron.Boundary
variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {P : Set E} {W : Submodule ℝ E} {T : Set W}

/-- The area after a common planar thickening. -/
def area (P : Set E) (T : Set W) (x : E) : ℝ := volume.real (sectionAt P W x + T)

/-- Brunn–Minkowski in the common plane, including zero-area sections. -/
theorem root_concave (k : IsCompact P) (v : Convex ℝ P) (d : finrank ℝ W = 2)
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty) :
    ConcaveOn ℝ P (fun x => Real.sqrt (area P T x)) := by
  refine ⟨v,?_⟩
  intro x hx y hy a b ha hb e
  have n (z) (hz : z ∈ P) : (sectionAt P W z + T).Nonempty :=
    Set.Nonempty.add (show (sectionAt P W z).Nonempty from
      ⟨0,by simpa [sectionAt] using hz⟩) nt
  have sub : a • (sectionAt P W x + T) + b • (sectionAt P W y + T) ⊆
      sectionAt P W (a • x + b • y) + T := by
    rintro _ ⟨_,⟨_,⟨p,hp,q,hq,rfl⟩,rfl⟩,_,⟨_,⟨r,hr,s,hs,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,section_mix v hp hr ha hb e,_,vt hq hs ha hb e,?_⟩
    change a • p + b • r + (a • q + b • s) = a • (p+q) + b • (r+s)
    rw [smul_add,smul_add,add_add_add_comm]
  have fin : volume (sectionAt P W (a • x+b • y) + T) ≠ ∞ :=
    ((section_compact k W (a • x+b • y)).add kt).measure_lt_top.ne
  have bm := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le (by omega : finrank ℝ W ≠ 0)
    (n x hx) (n y hy) ((section_compact k W y).add kt).measurableSet.nullMeasurableSet
    ha hb (ne_top_of_le_ne_top fin (measure_mono sub))
  simp only [d,Nat.cast_ofNat,← one_div,← Real.sqrt_eq_rpow] at bm
  exact bm.trans (Real.sqrt_le_sqrt (ENNReal.toReal_mono fin (measure_mono sub)))

/-- Projected superlevel sets, defined on actual fibres, without choosing
a measurable family of origins. -/
def level (P : Set E) (p : E →ₗ[ℝ] X) (f : E → ℝ) (s : ℝ) :=
  p '' {x | x ∈ P ∧ s ≤ f x}

def gain (P : Set E) (p : E →ₗ[ℝ] X) (f : E → ℝ) (c : ℝ) :=
  ∫⁻ s in Ioi c, volume (mid (level P p f s)) - volume (level P p f s)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem constant_of_gain_zero {p : E →ₗ[ℝ] X} {f : E → ℝ} {c : ℝ}
    (base : Body (p '' P)) (bad : ¬ HasCentre (p '' P))
    (conc : ConcaveOn ℝ P (fun x => Real.sqrt (f x))) (hc : 0 ≤ c)
    (lo : ∀ x ∈ P, c ≤ f x) (zero : gain P p f c = 0) : ∀ x ∈ P, f x = c := by
  intro x hx
  refine le_antisymm ?_ (lo x hx)
  by_contra! hi
  have pos : 0 < gain P p f c := by
    unfold gain
    refine gain_pos base bad (J := level P p f) (c := c) (fun _ => ?_) ?_
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨y,hy.1,rfl⟩
    intro t ht lt
    let r := (1-t) * Real.sqrt c + t * Real.sqrt (f x)
    have root : Real.sqrt c < r := by
      unfold r
      nlinarith [mul_pos ht (sub_pos.mpr (Real.sqrt_lt_sqrt hc hi))]
    have b : c < r^2 := by
      nlinarith [Real.sq_sqrt hc,Real.sqrt_nonneg c]
    refine ⟨r^2,b,t • p x,?_⟩
    rintro s hs _ ⟨y,hy,rfl⟩
    have hu := conc.1 hy hx (sub_nonneg.mpr lt.le) ht.le (sub_add_cancel _ _)
    refine ⟨_,⟨hu,hs.2.le.trans ?_⟩,by simp⟩
    have m : r ≤ Real.sqrt (f ((1-t) • y+t • x)) :=
      (add_le_add_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (lo y hy))
        (sub_nonneg.mpr lt.le)) _).trans
          (conc.2 hy hx (sub_nonneg.mpr lt.le) ht.le (sub_add_cancel _ _))
    exact (pow_le_pow_left₀ ((Real.sqrt_nonneg c).trans root.le) m 2).trans_eq
      (Real.sq_sqrt (hc.trans (lo _ hu)))
  exact pos.ne' zero

/-- Rigidity step in the boundary-area test. The vanishing of the
integrated midpoint gain is the input from the first variation. -/
theorem uniform_of_gain_zero {S : Submodule ℝ E} {p : E →ₗ[ℝ] X}
    (k : IsCompact P) (v : Convex ℝ P) (base : Body (p '' P)) (bad : ¬ HasCentre (p '' P))
    {T : Set ↥(directions P ⊓ S : Submodule ℝ E)}
    (d : finrank ℝ (directions P ⊓ S : Submodule ℝ E) = 2)
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    {c : ℝ} (hc : 0 < c) (lo : ∀ x ∈ P, c ≤ area P T x)
    (zero : gain P p (area P T) c = 0) : UniformVolume P S := by
  have e := constant_of_gain_zero base bad (root_concave k v d kt vt nt) hc.le lo zero
  have same (x) (hx : x ∈ P) : volume (sectionAt P (directions P ⊓ S) x + T) =
      ENNReal.ofReal c := by
    rw [← e x hx,area,measureReal_def,ENNReal.ofReal_toReal
      ((section_compact k _ x).add kt).measure_lt_top.ne]
  obtain ⟨_,a,ha,_⟩ := base.full.mono interior_subset
  exact ⟨a,ha,T,kt,vt,nt,by rw [same _ ha]; exact (ENNReal.ofReal_pos.mpr hc).ne',
    fun x hx => (same _ hx).trans (same _ ha).symm⟩

end Matheron.Boundary
