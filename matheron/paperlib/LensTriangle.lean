import LensSlide
import TriangleMix
import HorizontalReduction

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D S : Set Base} {r : Base → ℝ}

/-- An arbitrary invertible affine image of the closed unit triangle. -/
def Triangular (D : Set Base) : Prop :=
  ∃ (e : Base ≃L[ℝ] Base) (o : Base), D = (fun x => o + e x) '' triangle

variable {e : Base ≃L[ℝ] Base} {o : Base}

private def strip (e : Base ≃L[ℝ] Base) (o : Base) (t : ℝ) :=
  (fun x => o+e x) '' {x ∈ triangle | t ≤ x.1}

private theorem full_strip (e : Base ≃L[ℝ] Base) (o : Base) {t : ℝ} (ht : 0 ≤ t) (u : t < 1) :
    (interior (strip e o t)).Nonempty := by
  let B : Set Base := {x | t < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1}
  have op : IsOpen B := (isOpen_lt (continuous_const (y := t))
    (continuous_fst : Continuous (Prod.fst : Base → ℝ))).inter
      ((isOpen_lt (continuous_const (y := (0:ℝ))) (continuous_snd : Continuous (Prod.snd : Base → ℝ))).inter
        (isOpen_lt (show Continuous (fun x : Base => x.1+x.2) by fun_prop)
          (continuous_const (y := (1:ℝ)))))
  have sub : B ⊆ {x ∈ triangle | t ≤ x.1} :=
    fun _ h => ⟨⟨ht.trans h.1.le,h.2.1.le,h.2.2.le⟩,h.1.le⟩
  have n : B.Nonempty := by
    refine ⟨((1+t)/2,(1-t)/4),?_⟩
    change t < (1+t)/2 ∧ 0 < (1-t)/4 ∧ (1+t)/2 + (1-t)/4 < 1
    constructor <;> [linarith; constructor <;> linarith]
  let a := e.toHomeomorph.trans (Homeomorph.addLeft o)
  exact (n.image a).mono (interior_maximal (image_mono sub) (a.isOpenMap _ op))

/-- Once the first coordinate is truncated by t, the second coordinate
of the translation can move through the whole interval [-t,0]. -/
private theorem triangle_lens (d : D = (fun x => o + e x) '' triangle)
    {t a : ℝ} (ha : 0 ≤ a) (at' : a ≤ t) : lens D (e (t,-a)) = strip e o t := by
  have trans (x : Base) : o+e x-e (t,-a) = o+e (x-(t,-a)) := by rw [map_sub];abel
  subst D
  apply Subset.antisymm
  · rintro _ ⟨⟨x,hx,rfl⟩,h⟩
    change o+e x-e (t,-a) ∈ (fun y => o+e y) '' triangle at h
    rw [trans] at h
    obtain ⟨y,hy,eq⟩ := h
    have same := e.injective (add_left_cancel eq)
    rw [same] at hy
    exact ⟨x,⟨hx,sub_nonneg.mp hy.1⟩,rfl⟩
  · rintro _ ⟨x,⟨⟨i,j,k⟩,lt⟩,rfl⟩
    refine ⟨⟨x,⟨i,j,k⟩,rfl⟩,x-(t,-a),?_,(trans x).symm⟩
    change 0 ≤ x.1-t ∧ 0 ≤ x.2- -a ∧ x.1-t+(x.2- -a) ≤ 1
    exact ⟨sub_nonneg.mpr lt,by linarith,by linarith⟩

/-- A displacement with a unique realization pairs its two endpoints. -/
private theorem unique_pair (h : MomentEven D r 1) (k : IsCompact D) (b : Convex ℝ D)
    (full : (interior D).Nonempty) (c : ContinuousOn r D)
    (d : D = (fun x => o + e x) '' triangle)
    {p q : Base} (hp : p ∈ triangle) (hq : q ∈ triangle)
    (only : ∀ z ∈ triangle, z-(p-q) ∈ triangle → z=p) :
    r (o+e p) = r (o+e q) := by
  have v : e (p-q) ∈ D-D := by
    rw [d]
    exact ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,by simp [map_sub]⟩
  obtain ⟨x,⟨i,j⟩,eq⟩ := h.matching k b full c v
  change x-e (p-q) ∈ D at j
  rw [d] at i j
  obtain ⟨z,hz,rfl⟩ := i
  rw [add_sub_assoc,← map_sub] at j eq
  obtain ⟨y,hy,t⟩ := j
  rw [e.injective (add_left_cancel t)] at hy
  rwa [only z hz hy,sub_sub_cancel] at eq

/-- All triangles, with arbitrary orientation and aspect ratio. Only the
first moment is required, including at a flat top or an infinite slope. -/
theorem MomentEven.constant_triangle (h : MomentEven D r 1) (k : IsCompact D)
    (full : (interior D).Nonempty) (b : ConcaveOn ℝ D r) (c : ContinuousOn r D)
    (tri : Triangular D) : ∀ x ∈ D, ∀ y ∈ D, r x = r y := by
  obtain ⟨e,o,d⟩ := tri
  let f (z : Base) := r (o+e z)
  have pair := @unique_pair D r e o h k b.1 full c d
  have top (s t : ℝ) (i : 0 ≤ s) (j : 0 ≤ t) (u : s+t = 1) : f (s,t) = f (0,0) := by
    refine pair (p := (s,t)) (q := (0,0)) ⟨i,j,u.le⟩ (by norm_num [triangle]) ?_
    rintro ⟨x,y⟩ ⟨_,_,a⟩ ⟨m,n,_⟩
    simp only [Prod.fst_sub,Prod.snd_sub] at m n
    exact Prod.ext (by linarith) (by linarith)
  have base (s : ℝ) (i : 0 ≤ s) (j : s ≤ 1) : f (s,0) = f (0,0) := by
    refine Eq.trans ?_ (top 0 1 le_rfl zero_le_one (by norm_num))
    refine pair (p := (s,0)) (q := (0,1)) ⟨i,le_rfl,by simpa using j⟩ (by norm_num [triangle]) ?_
    rintro ⟨x,y⟩ ⟨_,l,_⟩ ⟨m,_,n⟩
    simp only [Prod.fst_sub,Prod.snd_sub] at m n
    exact Prod.ext (by linarith) (by linarith)
  have flat (z) (hz : z ∈ D) : r z = f (0,0) := by
    rw [d] at hz
    obtain ⟨⟨s,t⟩,⟨i,j,l⟩,rfl⟩ := hz
    change 0 ≤ s at i
    change 0 ≤ t at j
    change s+t ≤ 1 at l
    rcases i.eq_or_lt with e0 | pos
    · subst s
      refine Eq.trans ?_ (top 1 0 zero_le_one le_rfl (by norm_num))
      refine pair (p := (0,t)) (q := (1,0)) ⟨le_rfl,j,l⟩ (by norm_num [triangle]) ?_
      rintro ⟨x,y⟩ ⟨m,_,_⟩ ⟨_,u,v⟩
      simp only [Prod.fst_sub,Prod.snd_sub] at u v
      exact Prod.ext (by linarith) (by linarith)
    rcases j.eq_or_lt with t0 | tp
    · subst t
      exact base s i (by linarith)
    let w := 1-s
    have wt : t ≤ w := by unfold w;linarith
    have wp := tp.trans_le wt
    have lt : w < 1 := by unfold w;linarith
    let a := t/w
    have nonneg : 0 ≤ a := div_nonneg j wp.le
    have other : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_one wp).mpr wt)
    have mid : e (w,-t) = a • e (w,-w) + (1-a) • e (w,-(0:ℝ)) := by
      rw [← map_smul,← map_smul,← map_add]
      congr 1
      ext
      · simp;ring
      · simp [show a*w = t by exact div_mul_cancel₀ _ wp.ne']
    have mem : o+e (1,0) ∈ strip e o w :=
      ⟨(1,0),⟨by norm_num [triangle],lt.le⟩,rfl⟩
    have m := h.slide k b c nonneg other (by ring) mid (triangle_lens d wp.le le_rfl)
      (triangle_lens d j wt) (triangle_lens d le_rfl wp.le) (full_strip e o wp.le lt) mem
    have u (v : ℝ) : o+e (1,0)-e (w,-v) = o+e (s,v) := by
      rw [add_sub_assoc,← map_sub,show ((1,0):Base)-(w,-v) = (s,v) by ext <;> simp [w]]
    rw [u,u,u] at m
    change f (s,t) = a*f (s,w)+(1-a)*f (s,0) at m
    change f (s,t) = _
    rw [m,top s w i wp.le (by unfold w;ring),base s i (by linarith)]
    ring
  exact fun x hx y hy => (flat x hx).trans (flat y hy).symm

theorem PlanarCase.not_triangular (h : PlanarCase D r) : ¬ Triangular D := by
  intro t
  obtain ⟨x,hx,y,hy,_,_,ne,_⟩ := h.varies
  exact ne (h.parity.first.constant_triangle h.compact h.full h.concave h.continuous t x
    (interior_subset hx) y (interior_subset hy))

end Matheron.Fibre.Modes.Horizontal
