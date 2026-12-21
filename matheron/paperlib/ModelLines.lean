import SquareShapes
import TemplateLines
import CommonCurve
import PointContacts

/-! A generic copy and a line cancellation at the same exposed point
force one coordinate of the projected model to be constant whenever
the sum of the two models is a parallelogram. -/
open Set MeasureTheory Module Filter Matheron.Contact Matheron.Liu Matheron.FourRays
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))
local notation "Pair" => ℝ × ℝ
variable {K L P Q : Set E} {W : Submodule ℝ E} {σ : E →ₗ[ℝ] W}
    {e e' : Frame} {R S : Set Y} {f g : V → ℂ}

private theorem fixed_of_shared {U T : Set ↥W} {v : W}
    (shared : SharedLines (shifted U v) (shifted T v)) (kt : IsCompact T)
    {μ : ↥W ≃L[ℝ] Pair} {c : Pair} (shape : (fun y => μ y - c) '' T = unitSquare) :
    FixedOn U (fun x => (μ x).1) ∨ FixedOn U (fun x => (μ x).2) := by
  by_contra! h
  have sq : (fun y => μ y - (c-μ v)) '' shifted T v = unitSquare := by
    rw [shifted,image_image]
    simp only [map_sub,sub_sub_sub_cancel_right]
    exact shape
  apply shared.not_parallelogram (shifted_compact kt v) μ _ sq
  · have a := h.1
    unfold FixedOn at a
    push Not at a
    obtain ⟨p,hp,q,hq,ne⟩ := a
    exact ⟨p-v,⟨p,hp,rfl⟩,q-v,⟨q,hq,rfl⟩,by simpa using ne⟩
  · have a := h.2
    unfold FixedOn at a
    push Not at a
    obtain ⟨p,hp,q,hq,ne⟩ := a
    exact ⟨p-v,⟨p,hp,rfl⟩,q-v,⟨q,hq,rfl⟩,by simpa using ne⟩

theorem add_shifted_model (T U : Set ↥W) (v : W) :
    T + shifted U v = shifted (T+U) v := by
  ext x
  constructor
  · rintro ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨a+b,⟨a,ha,b,hb,rfl⟩,show a+b-v = a+(b-v) by abel⟩
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
    exact ⟨a,ha,_,⟨b,hb,rfl⟩,show a+(b-v) = a+b-v by abel⟩

theorem ContactLines.fixed_model {hK : Body K} (lines : ContactLines hK P Q)
    (sum : K = P+Q) (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dq : finrank ℝ (directions Q) = 4) (same : W = commonPlane P Q)
    (dim : finrank ℝ W = 2) (ret : ∀ z : W, σ z = z) (no : ¬ Splits (K-K))
    (pa : ∀ z, (e z).1 = 0 ↔ z ∈ directions P)
    (pb : ∀ z, (e' z).1 = 0 ↔ z ∈ directions Q)
    (ks : IsCompact S) (ns : S.Nonempty)
    (ga : GenericCopies (e '' Q) R) (gb : GenericCopies (e' '' P) S)
    {μ : ↥W ≃L[ℝ] Pair} {c : Pair} :
    let U := frameFibre e σ '' R
    let T := frameFibre e' σ '' S + U
    Body T → (fun y => μ y - c) '' T = unitSquare →
      FixedOn U (fun x => (μ x).1) ∨ FixedOn U (fun x => (μ x).2) := by
  subst W
  intro U T body shape
  obtain ⟨A,hA,copies⟩ := ga
  have tests := lines.templates sum kp vp kq vq dq dim no e pa
  obtain ⟨r,test,hr⟩ := (dense_of_mem_residual (tests.and (eventually_mem_set.mpr hA))).nonempty
  obtain ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,face,run⟩ := test 1 one_ne_zero
  rw [sum] at hz
  obtain ⟨p,hp,q,hq,rfl⟩ := hz
  obtain ⟨v,hv⟩ := exposed_model sum (frame_body e hK) hp hq
    (show commonPlane P Q = commonPlane Q P from inf_comm _ _) ret pa face (copies r hr 1 one_ne_zero)
  have check := run p hp q hq rfl e' σ S pb ret ks ns gb
  dsimp only at check
  rw [hv,add_shifted_model] at check
  have area := ENNReal.toReal_pos ((isOpen_interior.measure_pos volume body.full).trans_le
    (measure_mono interior_subset)).ne' body.compact.measure_lt_top.ne
  exact fixed_of_shared (check (by rwa [shifted_volume])) body.compact shape

/-- Only the minimum side needs the global faces. The other side
may be any located section, even one occurring at a single slope. -/
theorem LinesAtContacts.shared_at (lines : LinesAtContacts K P Q)
    (hK : Body K) (sum : K = P+Q) (kp : IsCompact P) (vp : Convex ℝ P)
    (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dq : finrank ℝ (directions Q) = 4) (same : W = commonPlane P Q)
    (dim : finrank ℝ W = 2) (ret : ∀ z : W, σ z = z) (no : ¬ Splits (K-K))
    {a b : BaseContact K} {U T : Set ↥W} (ma : LocatedAt P Q a U) (mb : ModelAt Q P b σ T)
    (body : Body (T+U)) :
    ∃ v, SharedLines (shifted U v) (shifted (T+U) v) ∧
      (T = 0 → ¬ VariationTest (shifted U v)) := by
  subst W
  obtain ⟨p,hp,q,hq,eq,v,hv⟩ := ma.location
  have ker : LinearMap.ker (frameBase b.frame) = directions Q :=
    SetLike.ext fun z => mb.kernel z
  have nc : (sectionAt Q (commonPlane P Q) q).Nonempty :=
    ⟨0,by simpa [sectionAt] using hq⟩
  have tr : T + sectionAt Q (commonPlane P Q) q = shifted (T+U) v := by
    rw [hv,add_shifted_model]
  have area : 0 < volume.real (T+U) :=
    ENNReal.toReal_pos ((isOpen_interior.measure_pos volume body.full).trans_le
      (measure_mono interior_subset)).ne' body.compact.measure_lt_top.ne
  obtain ⟨all,_,_,plus,minus⟩ := mb.faces _ nc
  have run := lines a ma.kernel p hp q hq eq.symm (frameBase b.frame) σ ker ret
  have share := run.shared hK sum kp vp dq dim ker ret (section_compact kq _ _)
    (section_convex vq _ _) nc (tr.symm ▸ shifted_compact body.compact v)
    (by rwa [tr,shifted_volume]) all plus minus no
  rw [tr,hv] at share
  refine ⟨v,share,?_⟩
  intro pt
  have ht : 0 < volume.real (T + sectionAt Q (commonPlane P Q) q) := by
    rwa [tr,shifted_volume]
  rw [pt,zero_add] at all plus minus ht
  rw [← hv]
  exact run.no_variation hK sum kp vp dq dim ker ret (section_compact kq _ _)
    (section_convex vq _ _) nc ht all plus minus no

/-- No genericity of the model locations is needed when the two
volume limits are available at their stated contacts. -/
theorem LinesAtContacts.fixed_model (lines : LinesAtContacts K P Q)
    (hK : Body K) (sum : K = P+Q) (kp : IsCompact P) (vp : Convex ℝ P)
    (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dq : finrank ℝ (directions Q) = 4) (same : W = commonPlane P Q)
    (dim : finrank ℝ W = 2) (ret : ∀ z : W, σ z = z) (no : ¬ Splits (K-K))
    {a b : BaseContact K} {U T : Set ↥W} (ma : ModelAt P Q a σ U) (mb : ModelAt Q P b σ T)
    {μ : ↥W ≃L[ℝ] Pair} {c : Pair}
    (body : Body (T+U)) (shape : (fun y => μ y - c) '' (T+U) = unitSquare) :
    FixedOn U (fun x => (μ x).1) ∨ FixedOn U (fun x => (μ x).2) := by
  obtain ⟨_,share,_⟩ := lines.shared_at hK sum kp vp kq vq dq same dim ret no ma.toLocatedAt mb body
  exact fixed_of_shared share body.compact shape

end Matheron.Boundary
