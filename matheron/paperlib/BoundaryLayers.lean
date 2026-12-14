import BoundaryMinimum
import BoundaryVariation

open Set Module MeasureTheory
open scoped Pointwise ENNReal
noncomputable section
namespace Matheron.Boundary
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : Set E} {W : Submodule ℝ E} {T : Set W} {p : E →ₗ[ℝ] Plane} {c : ℝ}

theorem mix_lower {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {A B : Set Y} (k : IsCompact B) {m : ℝ≥0∞} (ma : m ≤ volume A) (mb : m ≤ volume B)
    {t : ℝ} (ht : 0 < t) (lt : t < 1) :
    m ≤ volume ((1-t) • A + t • (-B)) := by
  by_cases z : m = 0
  · simp [z]
  have fin := ne_top_of_le_ne_top k.measure_lt_top.ne mb
  have b := TauCeti.volume_rpow_mul_volume_rpow_le (A := A)
    k.neg.measurableSet.nullMeasurableSet ht lt
  rw [Measure.measure_neg] at b
  refine le_trans ?_ b
  have e : m ^ (1-t) * m ^ t = m := by
    rw [← ENNReal.rpow_add _ _ z fin,sub_add_cancel,ENNReal.rpow_one]
  exact e.ge.trans (mul_le_mul' (ENNReal.rpow_le_rpow ma (sub_nonneg.mpr lt.le))
    (ENNReal.rpow_le_rpow mb ht.le))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem compact_blend (k : IsCompact P) (t : ℝ) : IsCompact (blend P t) :=
  (k.smul (1-t)).add (k.neg.smul t)

/-- Every original layer, interpolated with its reflection, is contained
in the corresponding layer of the interpolated body. -/
theorem blend_level (k : IsCompact P) (kt : IsCompact T) (vt : Convex ℝ T) (sym : -T = T)
    (p : E →ₗ[ℝ] Plane) {t : ℝ} (ht : 0 < t) (lt : t < 1) (s : ℝ) :
    blend (level P p (area P T) s) t ⊆
      level (blend P t) p (area (blend P t) T) s := by
  rintro _ ⟨_,⟨_,⟨x,⟨hx,lx⟩,rfl⟩,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩
  obtain ⟨y,⟨hy,ly⟩,ey⟩ := (show -z ∈ level P p (area P T) s from hz)
  let a := (1-t) • x+t • (-y)
  have u : a ∈ blend P t := ⟨_,⟨x,hx,rfl⟩,_,⟨-y,by simpa using hy,rfl⟩,rfl⟩
  refine ⟨a,⟨u,?_⟩,by simp [a,ey]⟩
  apply (ENNReal.ofReal_le_iff_le_toReal
    ((section_compact (compact_blend k t) W a).add kt).measure_lt_top.ne).mp
  refine (mix_lower (A := sectionAt P W x + T) ((section_compact k W y).add kt) (ENNReal.ofReal_le_of_le_toReal lx)
    (ENNReal.ofReal_le_of_le_toReal ly) ht lt).trans (measure_mono ?_)
  rintro _ ⟨_,⟨_,⟨u,hu,b,hb,rfl⟩,rfl⟩,_,⟨w,hw,rfl⟩,rfl⟩
  obtain ⟨v,hv,d,hd,e⟩ := (show -w ∈ sectionAt P W y + T from hw)
  change v+d = -w at e
  have neg : -d ∈ T := by rw [← sym,mem_neg,neg_neg];exact hd
  refine ⟨(1-t) • u + t • (-v),?_,_,vt hb neg (sub_nonneg.mpr lt.le) ht.le
    (sub_add_cancel _ _),?_⟩
  · change (1-t) • x+t • (-y) + ((1-t) • (u:E) + t • (-(v:E))) ∈ blend P t
    rw [add_add_add_comm,← smul_add,← smul_add,← neg_add]
    exact ⟨_,⟨_,hu,rfl⟩,_,⟨-(y+(v:E)),by rw [mem_neg,neg_neg];exact hv,rfl⟩,rfl⟩
  · change (1-t) • u+t • (-v)+((1-t) • b+t • (-d)) = (1-t) • (u+b)+t • w
    rw [add_add_add_comm,← smul_add,← smul_add,← neg_add,e,neg_neg]

def mass (P : Set E) (p : E →ₗ[ℝ] Plane) (T : Set W) (c : ℝ) :=
  ∫⁻ s in Ioi c, volume (level P p (area P T) s)

private theorem finite (k : IsCompact P) (kt : IsCompact T) :
    mass P p T c ≠ ∞ := by
  let C := W.subtype ⁻¹' (P-P)
  have kc : IsCompact C :=
    W.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage
      (by rw [sub_eq_add_neg]; exact k.add k.neg)
  let b := volume.real (C+T)
  have h : mass P p T c ≤ ∫⁻ s in Ioi c, (Iic b).indicator (fun _ => volume (p '' P)) s := by
    apply lintegral_mono
    intro s
    by_cases le : s ≤ b
    · rw [indicator_of_mem (show s ∈ Iic b from le)]
      apply measure_mono
      rintro _ ⟨x,⟨hx,_⟩,rfl⟩
      exact ⟨_,hx,rfl⟩
    rw [indicator_of_notMem (show s ∉ Iic b from le)]
    suffices e : level P p (area P T) s = ∅ by simp [e]
    apply eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨x,⟨hx,lx⟩,rfl⟩
    apply le
    refine lx.trans (measureReal_mono ?_ (kc.add kt).measure_lt_top.ne)
    rintro _ ⟨u,hu,y,hy,rfl⟩
    exact ⟨u,⟨x+u,hu,x,hx,add_sub_cancel_left x (u:E)⟩,y,hy,rfl⟩
  apply ne_top_of_le_ne_top _ h
  rw [lintegral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioi_inter_Iic,setLIntegral_const,Real.volume_Ioc]
  exact ENNReal.mul_ne_top (k.image p.continuous_of_finiteDimensional).measure_lt_top.ne
    ENNReal.ofReal_ne_top

/-- Volume of the layers strictly above the reference area, as the
summand is interpolated with its reflection. -/
def excess (P : Set E) (p : E →ₗ[ℝ] Plane) (T : Set W) (c t : ℝ) :=
  (mass (blend P t) p T c).toReal

theorem layer_comparison (k : IsCompact P) (n : P.Nonempty)
    (kt : IsCompact T) (vt : Convex ℝ T) (sym : -T = T) (p : E →ₗ[ℝ] Plane)
    (c : ℝ) (t : ℝ) (h : t ∈ Ioo (0:ℝ) 1) :
    (∫⁻ s in Ioi c, volume (blend (level P p (area P T) s) t) -
      volume (level P p (area P T) s)) ≤ ENNReal.ofReal (excess P p T c t - excess P p T c 0) := by
  have start : blend P 0 = P := by
    simp [blend,zero_smul_set n.neg]
  have anti : Antitone (fun s => volume (level P p (area P T) s)) := by
    intro a b le
    apply measure_mono
    rintro _ ⟨x,⟨hx,lx⟩,rfl⟩
    exact ⟨x,⟨hx,le.trans lx⟩,rfl⟩
  have first (s) : volume (level P p (area P T) s) ≤ volume (blend (level P p (area P T) s) t) :=
    mix_lower ((compact_superlevel k kt s).image p.continuous_of_finiteDimensional)
      le_rfl le_rfl h.1 h.2
  rw [excess,excess,start,ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (finite (compact_blend k t) kt),ENNReal.ofReal_toReal (finite k kt)]
  have fi : mass P p T c ≠ ∞ := finite k kt
  unfold mass at fi ⊢
  rw [lintegral_sub anti.measurable fi (Filter.Eventually.of_forall first)]
  exact tsub_le_tsub (lintegral_mono (fun s => measure_mono (blend_level k kt vt sym p h.1 h.2 s)))
    le_rfl

end Matheron.Boundary
