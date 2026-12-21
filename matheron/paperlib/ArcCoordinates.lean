import ArcWidth
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Tangential coordinates with a shear parallel to each chord.
All metric assertions are in the original Euclidean plane. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

structure ArcChart where
  e : OrthonormalBasis (Fin 2) ℝ E
  p : E
  q : ℝ

namespace ArcChart

variable (A : ArcChart) {K : Set E}

def depth (y : E) := ⟪A.e 1,A.p-y⟫
def abscissa (y : E) := ⟪A.e 0,y-A.p⟫ + A.q * A.depth y
def coords (y : E) : ℝ × ℝ := (A.abscissa y,A.depth y)

@[simp] theorem origin : A.coords A.p = 0 := by
  simp [coords,abscissa,depth]

theorem continuous_coords : Continuous A.coords := by
  unfold coords abscissa depth
  fun_prop

theorem image_convex (cv : Convex ℝ K) : Convex ℝ (A.coords '' K) := by
  rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ a b ha hb eq
  refine ⟨_,cv hy hz ha hb eq,?_⟩
  rw [show b = 1-a by linarith]
  ext <;> simp only [coords,abscissa,depth,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,inner_add_right,inner_sub_right,real_inner_smul_right] <;> ring

theorem dist_sq (y z : E) :
    dist y z ^ 2 = ((A.abscissa y - A.abscissa z) - A.q * (A.depth y - A.depth z))^2 +
      (A.depth y - A.depth z)^2 := by
  rw [dist_eq_norm,← A.e.sum_sq_inner_right,Fin.sum_univ_two]
  simp only [abscissa,depth,inner_sub_right]
  ring

theorem inner_diff (v y z : E) :
    ⟪v,y⟫ - ⟪v,z⟫ = ⟪A.e 0,v⟫ * (A.abscissa y - A.abscissa z) -
      (⟪A.e 1,v⟫ + A.q * ⟪A.e 0,v⟫) * (A.depth y - A.depth z) := by
  rw [← inner_sub_right,← A.e.sum_inner_mul_inner,Fin.sum_univ_two,
    real_inner_comm v (A.e 0),real_inner_comm v (A.e 1)]
  simp only [abscissa,depth,inner_sub_right]
  ring

def chord (K : Set E) (h : ℝ) := {y ∈ K | A.depth y = h}

theorem dist_on_chord {y z : E} (eq : A.depth y = A.depth z) :
    dist y z = |A.abscissa y-A.abscissa z| := by
  have e := A.dist_sq y z
  rw [eq,sub_self,mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at e
  exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp (by rwa [sq_abs])

theorem chord_diameter (k : IsCompact K) (cv : Convex ℝ K) {c : E} (hp : A.p ∈ K)
    (hc : c ∈ K) (mid : A.abscissa c = 0) {h : ℝ} (ph : 0 < h) (deep : 2*h ≤ A.depth c) :
    Metric.diam (A.chord K h) = chordWidth (A.coords '' K) h := by
  have top : (0,0) ∈ A.coords '' K := ⟨_,hp,A.origin⟩
  have ctr : (0,A.depth c) ∈ A.coords '' K := ⟨_,hc,by rw [coords,mid]⟩
  obtain ⟨U,L,⟨y,hy,ey⟩,⟨z,hz,ez⟩,ends,eq⟩ :=
    chord_ends (k.image A.continuous_coords) (A.image_convex cv) top ctr ph deep
  obtain ⟨yu,yd⟩ := Prod.mk.inj ey
  obtain ⟨zl,zd⟩ := Prod.mk.inj ez
  have mem (x : E) (hx : x ∈ A.chord K h) : -L ≤ A.abscissa x ∧ A.abscissa x ≤ U :=
    ends _ ⟨x,hx.1,by rw [coords,hx.2]⟩
  rw [eq]
  have iy : y ∈ A.chord K h := ⟨hy,yd⟩
  have iz : z ∈ A.chord K h := ⟨hz,zd⟩
  have le := (mem y iy).1.trans (mem y iy).2
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (by linarith : 0 ≤ U+L)
    intro w hw v hv
    rw [A.dist_on_chord (hw.2.trans hv.2.symm)]
    exact abs_le.mpr ⟨by linarith [(mem w hw).1,(mem v hv).2],
      by linarith [(mem w hw).2,(mem v hv).1]⟩
  · have b := Metric.dist_le_diam_of_mem (k.isBounded.subset
      (show A.chord K h ⊆ K from fun _ hx => hx.1)) iy iz
    rwa [A.dist_on_chord (iy.2.trans iz.2.symm),yu,zl,sub_neg_eq_add,abs_of_nonneg
      (by linarith : 0 ≤ U+L)] at b

def strip (K : Set E) (s t : ℝ) : Set E :=
  {y ∈ K | ∃ u ∈ Ioo s t, ∀ z ∈ K,
    u * A.abscissa z - A.depth z ≤ u * A.abscissa y - A.depth y}

theorem project_strip (K : Set E) (s t : ℝ) :
    A.abscissa '' A.strip K s t = {a | ∃ u ∈ Ioo s t, SupportsAt (A.coords '' K) a u} := by
  ext a
  constructor
  · rintro ⟨y,⟨hy,u,hu,h⟩,rfl⟩
    refine ⟨u,hu,A.depth y,⟨_,hy,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact h z hz
  · rintro ⟨u,hu,d,⟨y,hy,eq⟩,h⟩
    obtain ⟨ea,ed⟩ := Prod.mk.inj eq
    refine ⟨y,⟨hy,u,hu,fun z hz => ?_⟩,ea⟩
    rw [ea,ed]
    exact h _ ⟨z,hz,rfl⟩

theorem strip_interval (k : IsCompact K) (cv : Convex ℝ K) {a b s t : ℝ}
    (l : SupportsAt (A.coords '' K) a s) (r : SupportsAt (A.coords '' K) b t)
    (left : ∀ w, SupportsAt (A.coords '' K) w s → w ≤ a)
    (right : ∀ w, SupportsAt (A.coords '' K) w t → b ≤ w) :
    Ioo a b ⊆ A.abscissa '' A.strip K s t ∧ A.abscissa '' A.strip K s t ⊆ Icc a b := by
  rw [project_strip]
  constructor
  · intro w hw
    obtain ⟨sup,lo,hi⟩ := (arc_interval (k.image A.continuous_coords) (A.image_convex cv)
      l r left right).1 hw
    exact ⟨_,⟨lo,hi⟩,sup⟩
  · rintro w ⟨u,hu,h⟩
    exact ⟨le_of_not_gt fun q => hu.1.not_ge (h.ordered l q),
      le_of_not_gt fun q => hu.2.not_ge (r.ordered h q)⟩

end ArcChart
end Matheron.Contact
