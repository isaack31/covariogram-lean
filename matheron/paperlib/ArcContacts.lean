import ChordCaps
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! Project a lower boundary arc to the horizontal axis. A corner
can admit several slopes. Any selection gives the same interval up
to its endpoints when the inner ends of the supporting faces are used. -/
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Matheron.Contact

def SupportsAt (D : Set (ℝ × ℝ)) (a t : ℝ) : Prop :=
  ∃ h : ℝ, (a,h) ∈ D ∧ ∀ p ∈ D, t*p.1-p.2 ≤ t*a-h

variable {D : Set (ℝ × ℝ)} {a b s t : ℝ}

theorem SupportsAt.ordered (u : SupportsAt D a s) (v : SupportsAt D b t)
    (ab : a < b) : s ≤ t := by
  obtain ⟨x,hx,f⟩ := u
  obtain ⟨y,hy,g⟩ := v
  by_contra! h
  have l := f _ hy
  have r := g _ hx
  dsimp only at l r
  linarith only [l,r,mul_pos (sub_pos.mpr h) (sub_pos.mpr ab)]

/-- A support of finite slope exists at any strictly interior
abscissa, even for a segment. -/
theorem exists_inner_slope (k : IsCompact D) (cv : Convex ℝ D)
    {p q : ℝ × ℝ} (hp : p ∈ D) (hq : q ∈ D) (pl : p.1 < a) (qr : a < q.1) :
    ∃ t, SupportsAt D a t := by
  let I := D ∩ {v | v.1 = a}
  have ne : I.Nonempty := by
    have hc : Convex ℝ (Prod.fst '' D) := cv.linear_image (LinearMap.fst ℝ ℝ ℝ)
    obtain ⟨v,hv,eq⟩ := hc.ordConnected.out (mem_image_of_mem Prod.fst hp)
      (mem_image_of_mem Prod.fst hq) (show a ∈ Icc p.1 q.1 from ⟨pl.le,qr.le⟩)
    exact ⟨v,hv,eq⟩
  have ki : IsCompact I := k.inter_right (isClosed_eq continuous_fst continuous_const)
  obtain ⟨⟨x,h⟩,⟨mem,eq⟩,bottom⟩ := ki.exists_isMinOn ne continuous_snd.continuousOn
  change x = a at eq
  subst x
  let L := {m : ℝ | ∃ u ∈ D, u.1 < a ∧ (h-u.2)/(a-u.1) = m}
  have ln : L.Nonempty := ⟨_,p,hp,pl,rfl⟩
  have upper (v : ℝ × ℝ) (hv : v ∈ D) (b : a < v.1) :
      ∀ m ∈ L, m ≤ (v.2-h)/(v.1-a) := by
    rintro _ ⟨u,hu,c,rfl⟩
    have pos := sub_pos.mpr (c.trans b)
    have pt := cv hu hv (div_nonneg (sub_nonneg.mpr b.le) pos.le)
      (div_nonneg (sub_nonneg.mpr c.le) pos.le)
      (show (v.1-a)/(v.1-u.1) + (a-u.1)/(v.1-u.1) = 1 by field_simp; ring)
    have cut := bottom (show _ ∈ I from ⟨pt,by
      simp only [mem_ofPred_eq,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
      field_simp
      ring⟩)
    change h ≤ (v.1-a)/(v.1-u.1) * u.2 + (a-u.1)/(v.1-u.1) * v.2 at cut
    field_simp at cut
    rw [div_le_div_iff₀ (sub_pos.mpr c) (sub_pos.mpr b)]
    linarith
  refine ⟨sSup L,h,mem,fun v hv => ?_⟩
  rcases lt_trichotomy v.1 a with l|e|r
  · have cut := le_csSup (show BddAbove L from ⟨_,upper q hq qr⟩)
      (show (h-v.2)/(a-v.1) ∈ L from ⟨v,hv,l,rfl⟩)
    linarith only [(div_le_iff₀ (sub_pos.mpr l)).mp cut]
  · have lo : h ≤ v.2 := bottom (show v ∈ I from ⟨hv,e⟩)
    rw [e]
    linarith
  · have cut := csSup_le ln (upper v hv r)
    linarith only [(le_div_iff₀ (sub_pos.mpr r)).mp cut]

open scoped Classical in
def graphSlope (D : Set (ℝ × ℝ)) (a : ℝ) :=
  if h : ∃ t, SupportsAt D a t then h.choose else 0

def arcDomain (D : Set (ℝ × ℝ)) (s t : ℝ) : Set ℝ :=
  {u | SupportsAt D u (graphSlope D u) ∧ s < graphSlope D u ∧ graphSlope D u < t}

theorem arc_interval (k : IsCompact D) (cv : Convex ℝ D)
    (l : SupportsAt D a s) (r : SupportsAt D b t)
    (left : ∀ u, SupportsAt D u s → u ≤ a) (right : ∀ u, SupportsAt D u t → b ≤ u) :
    Ioo a b ⊆ arcDomain D s t ∧ arcDomain D s t ⊆ Icc a b := by
  constructor
  · rintro u ⟨au,ub⟩
    obtain ⟨_,hl,_⟩ := id l
    obtain ⟨_,hr,_⟩ := id r
    have e := exists_inner_slope k cv hl hr au ub
    have h : SupportsAt D u (graphSlope D u) := by
      rw [graphSlope,dite_eq_left e]
      exact e.choose_spec
    refine ⟨h,lt_of_le_of_ne (l.ordered h au) ?_,lt_of_le_of_ne (h.ordered r ub) ?_⟩
    · exact fun eq => au.not_ge (left u (eq.symm ▸ h))
    · exact fun eq => ub.not_ge (right u (eq ▸ h))
  · rintro u ⟨h,lo,hi⟩
    exact ⟨le_of_not_gt fun v => lo.not_ge (h.ordered l v),
      le_of_not_gt fun v => hi.not_ge (r.ordered h v)⟩

end Matheron.Contact
