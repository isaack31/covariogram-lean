import GenericContacts
import IrreducibleSix

/-! A contained template need not have positive volume. A single tight
interior fibre forces all the fibres to be translates of the template. -/
open Set Filter Matheron.Contact Matheron.Boundary
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Liu

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

def WidthGap (J : Set (X × Y)) (T : Set Y) (f : Y →L[ℝ] ℝ) (x : X) (d : ℝ) : Prop :=
  ∃ p ∈ sec4 J x, ∃ q ∈ sec4 J x, ∀ u ∈ T, ∀ v ∈ T, f u - f v + d ≤ f p - f q

theorem width_gain {J : Set (X × Y)} {T : Set Y} {a : X} {b : Y}
    (cv : Convex ℝ J) (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    (all : ∀ x ∈ Prod.fst '' J, ∃ c : Y, (fun u => u-c) '' T ⊆ sec4 J x)
    (strict : (fun u => u-b) '' T ⊂ sec4 J a) :
    ∃ (f : Y →L[ℝ] ℝ) (ε : ℝ), 0 < ε ∧ ∀ x ∈ Prod.fst '' J,
      ∀ t ∈ Icc (0:ℝ) 1, WidthGap J T f ((1-t) • x + t • a) (ε*t) := by
  obtain ⟨z,hz,out⟩ := Set.not_subset.mp strict.2
  have bad : z+b ∉ T := fun h => out ⟨z+b,h,add_sub_cancel_right _ _⟩
  obtain ⟨f,d,less,more⟩ := geometric_hahn_banach_closed_point vt kt.isClosed bad
  obtain ⟨u,hu,hi⟩ := kt.exists_isMaxOn nt f.continuous.continuousOn
  obtain ⟨v,hv,lo⟩ := kt.exists_isMinOn nt f.continuous.continuousOn
  refine ⟨f,f (z+b)-f u,sub_pos.mpr ((less u hu).trans more),?_⟩
  intro x hx t ht
  obtain ⟨c,hc⟩ := all x hx
  have mix {p q : Y} (hp : p ∈ sec4 J x) (hq : q ∈ sec4 J a) :
      (1-t) • p + t • q ∈ sec4 J ((1-t) • x + t • a) :=
    cv (show (x,p) ∈ J from hp) (show (a,q) ∈ J from hq)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  refine ⟨_,mix (hc ⟨u,hu,rfl⟩) hz,_,mix (hc ⟨v,hv,rfl⟩) (strict.1 ⟨v,hv,rfl⟩),?_⟩
  intro p hp q hq
  have h : f p - f q ≤ f u - f v := sub_le_sub (hi hp) (lo hq)
  refine (add_le_add h (le_refl _)).trans (le_of_eq ?_)
  simp only [map_add,map_sub,map_smul,smul_eq_mul]
  ring

private theorem extend_line {D : Set X} {a : X} (ia : a ∈ interior D) (x : X) :
    ∃ y ∈ D, ∃ t ∈ Ioc (0:ℝ) 1, (1-t) • y + t • x = a := by
  have tend : Tendsto (fun r : ℝ => a + r • (a-x)) (𝓝[>] 0) (𝓝 a) := by
    have h : Continuous (fun r : ℝ => a + r • (a-x)) := by fun_prop
    have j := h.continuousWithinAt (s := Ioi 0) (x := 0)
    unfold ContinuousWithinAt at j
    simpa only [zero_smul,add_zero] using j
  obtain ⟨r,hy,hr⟩ := ((tend.eventually (mem_interior_iff_mem_nhds.mp ia)).and
    self_mem_nhdsWithin).exists
  change 0 < r at hr
  let y := a + r • (a-x)
  let t := r / (1+r)
  have ht : 0 < t := by unfold t; positivity
  have lt : 0 < 1-t := sub_pos.mpr ((div_lt_one (by linarith : 0 < 1+r)).mpr (by linarith))
  have mix : t • x + (1-t) • y = a := by
    have j : (1-t)*r = t := by unfold t; field_simp; ring
    unfold y
    rw [smul_add,← mul_smul,j,smul_sub]
    rw [show t • x + ((1-t) • a + (t • a - t • x)) =
      t • a + (1-t) • a by abel,← add_smul,show t+(1-t)=1 by ring,one_smul]
  exact ⟨y,hy,t,⟨ht,by linarith only [lt]⟩,(add_comm _ _).trans mix⟩

/-- The same functional witnesses a strict width excess at every interior point. -/
theorem width_dichotomy {J : Set (X × Y)} {T : Set Y}
    (cv : Convex ℝ J) (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    (all : ∀ x ∈ Prod.fst '' J, ∃ c : Y, (fun u => u-c) '' T ⊆ sec4 J x) :
    (∀ x ∈ Prod.fst '' J, ∃ b : Y, sec4 J x = (fun u => u-b) '' T) ∨
    ∃ f : Y →L[ℝ] ℝ, ∀ x ∈ interior (Prod.fst '' J), ∃ d > 0, WidthGap J T f x d := by
  by_cases copies : ∀ x ∈ Prod.fst '' J, ∃ b : Y, sec4 J x = (fun u => u-b) '' T
  · exact .inl copies
  push Not at copies
  obtain ⟨a,ha,fail⟩ := copies
  obtain ⟨b,hb⟩ := all a ha
  obtain ⟨f,ε,he,gain⟩ := width_gain cv kt vt nt all
    (show (fun u => u-b) '' T ⊂ sec4 J a from ⟨hb,fun h => fail b (Subset.antisymm h hb)⟩)
  refine .inr ⟨f,?_⟩
  intro x hx
  obtain ⟨y,hy,t,ht,eq⟩ := extend_line hx a
  exact ⟨ε*t,mul_pos he ht.1,eq ▸ gain y hy t ⟨ht.1.le,ht.2⟩⟩

theorem WidthGap.not_subset {J : Set (X × Y)} {T : Set Y} {f : Y →L[ℝ] ℝ}
    {x : X} {d : ℝ} (h : WidthGap J T f x d) (hd : 0 < d) (b : Y) :
    ¬ sec4 J x ⊆ (fun u => u-b) '' T := by
  obtain ⟨p,hp,q,hq,le⟩ := h
  intro small
  obtain ⟨u,hu,rfl⟩ := small hp
  obtain ⟨v,hv,rfl⟩ := small hq
  have bound := le u hu v hv
  simp only [map_sub] at bound
  linarith

theorem copies_of_interior {J : Set (X × Y)} {T : Set Y}
    (v : Convex ℝ J) (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    (all : ∀ x ∈ Prod.fst '' J, ∃ s : Y, (fun u => u-s) '' T ⊆ sec4 J x)
    {a : X} {s : Y} (ia : a ∈ interior (Prod.fst '' J))
    (copy : sec4 J a = (fun u => u-s) '' T) :
    ∀ x ∈ Prod.fst '' J, ∃ b : Y, sec4 J x = (fun u => u-b) '' T := by
  exact (width_dichotomy v kt vt nt all).resolve_right fun ⟨_,h⟩ => by
    obtain ⟨_,hd,g⟩ := h a ia
    exact g.not_subset hd s copy.le

theorem splits_of_frame_copies {K P Q : Set E} {T : Set Y}
    (hK : Body K) (sum : K = P+Q) (v : Convex ℝ P)
    (rank : Module.finrank ℝ (directions Q) = 4) (e : Frame)
    (ker : ∀ z, (e z).1 = 0 ↔ z ∈ directions Q)
    (kt : IsCompact T) (nt : T.Nonempty)
    (copies : ∀ x ∈ Prod.fst '' (e '' P), ∃ s : Y,
      sec4 (e '' P) x = (fun t => t-s) '' T) : Splits K := by
  obtain ⟨u,hu⟩ := nt
  let C := (fun t : Y => e.symm (0,t-u)) '' T
  have c0 : 0 ∈ C := ⟨u,hu,by simp⟩
  have kc : IsCompact C := kt.image (show Continuous (fun t : Y => e.symm (0,t-u)) by fun_prop)
  have sub : C ⊆ directions Q := by
    rintro _ ⟨t,_,rfl⟩
    exact (ker _).mp (by simp)
  apply Splits.of_copies hK sum le_rfl v (four_proper rank).1 (four_proper rank).2 c0 kc sub
  intro x hx
  obtain ⟨s,copy⟩ := copies (e x).1 ⟨e x,⟨x,hx,rfl⟩,rfl⟩
  let w := e.symm ((e x).1,u-s)
  have coord (t : Y) : e (w + e.symm (0,t-u)) = ((e x).1,t-s) := by
    unfold w
    rw [map_add,e.apply_symm_apply,e.apply_symm_apply]
    apply Prod.ext
    · exact add_zero _
    · change u-s+(t-u) = t-s
      abel
  refine ⟨w,?_⟩
  ext z
  constructor
  · rintro ⟨hz,hm⟩
    have base := (ker _).mpr hm
    rw [map_sub,Prod.fst_sub,sub_eq_zero] at base
    have m : (e z).2 ∈ sec4 (e '' P) (e x).1 := by
      rw [← base]
      exact ⟨z,hz,rfl⟩
    rw [copy] at m
    obtain ⟨t,ht,eq⟩ := m
    refine ⟨w,rfl,_,⟨t,ht,rfl⟩,e.injective ?_⟩
    rw [coord]
    exact Prod.ext base.symm eq
  · rintro ⟨b,hb,_,⟨t,ht,rfl⟩,rfl⟩
    rw [mem_singleton_iff.mp hb]
    have m : ((e x).1,t-s) ∈ e '' P := by
      change t-s ∈ sec4 (e '' P) (e x).1
      rw [copy]
      exact ⟨t,ht,rfl⟩
    rw [← coord] at m
    obtain ⟨z,hz,eq⟩ := m
    change w + e.symm (0,t-u) ∈ P ∧ w + e.symm (0,t-u) - x ∈ directions Q
    refine ⟨by rw [← e.injective eq]; exact hz,(ker _).mp ?_⟩
    rw [map_sub,Prod.fst_sub,coord]
    exact sub_self _

theorem GenericCopies.width_excess {K P Q : Set E} {T : Set Y} {e : Frame}
    (gen : GenericCopies (e '' P) T) (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (rank : Module.finrank ℝ (directions Q) = 4)
    (ker : ∀ z, (e z).1 = 0 ↔ z ∈ directions Q)
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty) (no : ¬ Splits K) :
    ∃ f : Y →L[ℝ] ℝ, ∀ x ∈ interior (Prod.fst '' (e '' P)),
      ∃ d > 0, WidthGap (e '' P) T f x d := by
  have kc := k.image e.continuous
  have vc : Convex ℝ (e '' P) := v.linear_image e.toLinearEquiv.toLinearMap
  have all := (gen.contacts kc).1.everywhere kc vc nt
  exact (width_dichotomy vc kt vt nt all).resolve_left fun cp =>
    no (splits_of_frame_copies hK sum v rank e ker kt nt cp)

/-- Under failure of splitting, an interior fibre strictly contains a
translated template. The same template works for every interior point. -/
theorem GenericCopies.strict_interior {K P Q : Set E} {T : Set Y} {e : Frame}
    (gen : GenericCopies (e '' P) T) (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (rank : Module.finrank ℝ (directions Q) = 4)
    (ker : ∀ z, (e z).1 = 0 ↔ z ∈ directions Q)
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty) (no : ¬ Splits K) :
    ∀ x ∈ interior (Prod.fst '' (e '' P)), ∃ b : Y,
      (fun t => t-b) '' T ⊂ sec4 (e '' P) x := by
  have kc := k.image e.continuous
  have vc : Convex ℝ (e '' P) := v.linear_image e.toLinearEquiv.toLinearMap
  have all := (gen.contacts kc).1.everywhere kc vc nt
  intro x hx
  obtain ⟨b,hb⟩ := all x (interior_subset hx)
  obtain ⟨_,h⟩ := gen.width_excess hK sum k v rank ker kt vt nt no
  obtain ⟨_,hd,g⟩ := h x hx
  exact ⟨b,hb,g.not_subset hd b⟩

end Matheron.Liu
