import RadialBands
import SliceWidths
import Mathlib.Analysis.Convex.KreinMilman

/-! If the chord measure has finite support, every extreme point
projects to a knot or an endpoint. This also handles vertical faces. -/
open Set MeasureTheory Matheron.Corner
noncomputable section
namespace Matheron.FourRays

def FiniteHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : Set E) : Prop :=
  ∃ S : Set E, S.Finite ∧ T = convexHull ℝ S

namespace Panel
variable {D : Set (ℝ × ℝ)} (h : Panel D)

def FlatAt (D : Set (ℝ × ℝ)) (s : ℝ) : Prop :=
  ∃ x ∈ Icc (-1:ℝ) 1, ∃ y ∈ Icc (-1:ℝ) 1,
    x < s ∧ x+y = 2*s ∧ width D x + width D y = 2 * width D s

theorem between_knots {ρ : Measure ℝ} {c : ℝ}
    (hi : Integrable (fun a : ℝ => 1-a) ρ) (supp : ∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1)
    (rep : ∀ s ∈ Ico (0:ℝ) 1, width D s = c + ∫ a, 1-max s a ∂ρ)
    {S : Set ℝ} (cl : IsClosed S) (car : ∀ᵐ a ∂ρ, a ∈ S)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (out : s ∉ S) : FlatAt D s := by
  obtain ⟨δ,p,sub⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_Ioo.inter cl.isOpen_compl).mem_nhds ⟨hs,out⟩)
  let x := s-δ/2
  let y := s+δ/2
  have bx : x ∈ Metric.ball s δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    unfold x
    constructor <;> linarith
  have by' : y ∈ Metric.ball s δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    unfold y
    constructor <;> linarith
  have hx := (sub bx).1
  have hy := (sub by').1
  have e : x+y = 2*s := by unfold x y; ring
  have int (t : ℝ) (ht : t < 1) : Integrable (fun a => 1-max t a) ρ := by
    refine hi.mono' (by fun_prop) ?_
    filter_upwards [supp] with a ha
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (max_le ht.le ha.2))]
    exact sub_le_sub_left (le_max_right t a) _
  have eq : (∫ a, (1-max x a)+(1-max y a) ∂ρ) = ∫ a, (1-max s a)+(1-max s a) ∂ρ := by
    apply integral_congr_ae
    filter_upwards [car] with a ha
    have away : δ ≤ |a-s| := by
      rw [← Real.dist_eq]
      exact not_lt.mp fun lt => (sub (Metric.mem_ball.mpr lt)).2 ha
    rcases le_abs.mp away with l|r
    · rw [max_eq_right (show x ≤ a by unfold x; linarith),
        max_eq_right (show y ≤ a by unfold y; linarith),max_eq_right (show s ≤ a by linarith)]
    · rw [max_eq_left (show a ≤ x by unfold x; linarith),
        max_eq_left (show a ≤ y by unfold y; linarith),max_eq_left (show a ≤ s by linarith)]
      linarith only [e]
  rw [integral_add (int x hx.2) (int y hy.2),integral_add (int s hs.2) (int s hs.2)] at eq
  have inc : Ioo (0:ℝ) 1 ⊆ Icc (-1) 1 := Ioo_subset_Icc_self.trans
    (Icc_subset_Icc (by norm_num) le_rfl)
  refine ⟨x,inc hx,y,inc hy,sub_lt_self _ (half_pos p),e,?_⟩
  rw [rep x (Ioo_subset_Ico_self hx),rep y (Ioo_subset_Ico_self hy),
    rep s (Ioo_subset_Ico_self hs)]
  linarith only [eq]

include h

theorem reflect_flat {s : ℝ} (flat : FlatAt D (-s)) : FlatAt D s := by
  obtain ⟨x,hx,y,hy,lt,e,w⟩ := flat
  have neg {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : -t ∈ Icc (-1:ℝ) 1 :=
    ⟨neg_le_neg ht.2,by linarith only [ht.1]⟩
  refine ⟨-y,neg hy,-x,neg hx,by linarith,by linarith,?_⟩
  rw [h.even] at w
  rw [h.even,h.even,add_comm,w]

private theorem at_end {s z u v : ℝ} (hp : (s,z) ∈ D.extremePoints ℝ)
    (hu : (s,u) ∈ D) (hv : (s,v) ∈ D) (w : u-v = width D s) : z = v ∨ z = u := by
  have hz : z ∈ Icc v u := ⟨by linarith only [w,h.bound hu hp.1],
    by linarith only [w,h.bound hp.1 hv]⟩
  obtain ⟨a,b,ha,hb,e,ab⟩ := Icc_subset_segment hz
  have mid : (s,z) ∈ segment ℝ (s,v) (s,u) := by
    refine ⟨a,b,ha,hb,e,Prod.ext ?_ ab⟩
    change a*s+b*s = s
    rw [← add_mul,e,one_mul]
  simpa only [Prod.mk.injEq,true_and,eq_comm] using
    (mem_extremePoints_iff_forall_segment.mp hp).2 _ hv _ hu mid

theorem not_flat {s z : ℝ} (hp : (s,z) ∈ D.extremePoints ℝ) : ¬ FlatAt D s := by
  rintro ⟨x,hx,y,hy,lt,e,w⟩
  obtain ⟨u,v,hu,hv,ex⟩ := h.ends hx
  obtain ⟨a,b,ha,hb,ey⟩ := h.ends hy
  have mid {p q : ℝ} (l : (x,p) ∈ D) (r : (y,q) ∈ D) :
      (s,(p+q)/2) ∈ D ∧ z ≠ (p+q)/2 := by
    have pos : (0:ℝ) < 1/2 := by norm_num
    have eq : (1/2:ℝ) • (x,p) + (1/2:ℝ) • (y,q) = (s,(p+q)/2) := by
      ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> linarith
    refine ⟨eq ▸ h.convex l r pos.le pos.le (by norm_num),fun ez => ?_⟩
    rw [← ez] at eq
    exact lt.ne (congrArg Prod.fst (hp.2 l r ⟨_,_,pos,pos,by norm_num,eq⟩))
  exact (h.at_end hp (mid hu ha).1 (mid hv hb).1 (by linarith only [ex,ey,w])).elim
    (mid hv hb).2 (mid hu ha).2

theorem finite_hull_of_knots {ρ : Measure ℝ} {c : ℝ}
    (hi : Integrable (fun a : ℝ => 1-a) ρ) (supp : ∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1)
    (rep : ∀ s ∈ Ico (0:ℝ) 1, width D s = c + ∫ a, 1-max s a ∂ρ)
    {S : Set ℝ} (fin : S.Finite) (car : ∀ᵐ a ∂ρ, a ∈ S) : FiniteHull D := by
  let T := insert (-1:ℝ) (insert 0 (insert 1 (S ∪ (fun s => -s) '' S)))
  have ft : T.Finite := (((fin.union (fin.image _)).insert _).insert _).insert _
  have proj {s z : ℝ} (hp : (s,z) ∈ D.extremePoints ℝ) : s ∈ Icc (-1:ℝ) 1 := by
    rw [← h.proj]
    exact ⟨_,hp.1,rfl⟩
  have knots {s z : ℝ} (hp : (s,z) ∈ D.extremePoints ℝ) : s ∈ T := by
    by_contra out
    simp only [T,mem_insert_iff,mem_union,not_or] at out
    obtain ⟨left,zero,right,miss,opp⟩ := out
    have hs := proj hp
    apply h.not_flat hp
    rcases lt_or_gt_of_ne zero with lt|gt
    · apply h.reflect_flat
      apply between_knots hi supp rep fin.isClosed car ⟨neg_pos.mpr lt,by linarith only [lt_of_le_of_ne hs.1 (Ne.symm left)]⟩
      exact fun ha => opp ⟨-s,ha,neg_neg _⟩
    exact between_knots hi supp rep fin.isClosed car ⟨gt,lt_of_le_of_ne hs.2 right⟩ miss
  let V (s : ℝ) := {p ∈ D.extremePoints ℝ | p.1 = s}
  have fibres (s : ℝ) : (V s).Finite := by
    by_cases hs : s ∈ Icc (-1:ℝ) 1
    · obtain ⟨u,v,hu,hv,w⟩ := h.ends hs
      refine ((finite_singleton (s,u)).insert (s,v)).subset ?_
      rintro ⟨t,z⟩ ⟨hp,rfl⟩
      simp only [mem_insert_iff,mem_singleton_iff,Prod.mk.injEq,true_and]
      exact h.at_end hp hu hv w
    refine (finite_empty.subset ?_)
    rintro ⟨t,z⟩ ⟨hp,rfl⟩
    exact (hs (proj hp)).elim
  have f : (D.extremePoints ℝ).Finite :=
    (ft.biUnion (fun s _ => fibres s)).subset fun ⟨s,_⟩ hp =>
      mem_biUnion (knots hp) ⟨hp,rfl⟩
  exact ⟨_,f,by simpa only [(f.isClosed_convexHull ℝ).closure_eq] using
    (closure_convexHull_extremePoints h.compact h.convex).symm⟩

theorem interlaces (bad : ¬ FiniteHull D) : Interlaces (profileRay (width D)) := by
  obtain ⟨c,ρ,hc,sf,hi,supp,rep⟩ := decreasing_profile
    (h.concave.subset (Icc_subset_Icc (by norm_num) le_rfl) (convex_Icc _ _))
    h.decreasing (fun _ _ => measureReal_nonneg)
  rw [profile_as_chord rep]
  exact interlacing hc hi supp fun _ fin car => bad (h.finite_hull_of_knots hi supp rep fin car)

end Panel
end Matheron.FourRays
