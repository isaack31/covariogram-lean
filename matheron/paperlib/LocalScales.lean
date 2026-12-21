import CommonCurve

/-! A countable set of candidate scales on a nonmeagre set of
directions. In particular no restriction on the scale function is
needed if the base has even one corner. -/
open Set MeasureTheory Module Filter Matheron.Liu Matheron.Contact
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X₂ × X₄))
variable {K L P Q : Set E} {f g : V → ℂ} {p q x y : E}
    {a : BaseContact K} {e : Frame} {u : X₂} {T : Set ↥(commonPlane P Q)}


def inFibre (e : Frame) {W : Submodule ℝ E} (U : Set W) :=
  (fun w : W => (e w).2) '' U

theorem retract_inFibre {W : Submodule ℝ E} {σ : E →ₗ[ℝ] W}
    (ret : ∀ z : W, σ z = z) (zero : ∀ z : W, (e z).1 = 0) (U : Set W) :
    frameFibre e σ '' inFibre e U = U := by
  have inv (w : W) : frameFibre e σ (e w).2 = w := by
    change σ (e.symm (0,(e w).2)) = w
    rw [← zero w,Prod.mk.eta,e.symm_apply_apply,ret]
  rw [inFibre,image_image]
  simpa only [inv] using (image_id' (s := U))

def scaleModel (e : Frame) {W : Submodule ℝ E} (U : Set W) (r : ℝ) :=
  inFibre e (((1-r)/r) • U)

def HasScale (Q : Set E) (e : Frame) {W : Submodule ℝ E} (T : Set W) (u : X₂) (r : ℝ) :=
  r ∈ Ioc (0:ℝ) 1 ∧ StrictCopy (e '' Q) (scaleModel e T r) u

/-- Homothetic sections at both ends of a generic unoriented line.
A zero multiplier, represented by r = 1, is allowed. -/
def HomotheticEnds (Q : Set E) (e : Frame) {W : Submodule ℝ E} (T : Set W) : Prop :=
  ∀ᶠ z in residual ℝ,
    let v := unit2 0 + z • unit2 1
    (∃ r, HasScale Q e T v r) ∧ (∃ s, HasScale Q e T (-v) s)

/-- On a nonmeagre set of slopes one end, which may depend on the
slope, takes its multiplier in a countable set. -/
structure CountableScales (Q : Set E) (e : Frame) {W : Submodule ℝ E} (T : Set W) : Prop where
  shapes : HomotheticEnds Q e T
  few : ∃ D : Set ℝ, D.Countable ∧ ∃ᶠ z in residual ℝ,
    let v := unit2 0 + z • unit2 1
    ∃ r ∈ D, HasScale Q e T v r ∨ HasScale Q e T (-v) r

theorem strict_rescale {J : Set (X₂ × X₄)} {R : Set X₄}
    (plus : StrictCopy J R u) (minus : StrictCopy J R (-u)) :
    ∀ b : ℝ, b ≠ 0 → StrictCopy J R (b • u) := by
  have pos {v : X₂} (h : StrictCopy J R v) {t : ℝ} (p : 0 < t) :
      StrictCopy J R (t • v) := by
    obtain ⟨y,d,hy,face,copy⟩ := h
    refine ⟨y,d,hy,fun z hz le => face z hz ?_,copy⟩
    rwa [real_inner_smul_left,real_inner_smul_left,mul_le_mul_iff_right₀ p] at le
  intro b hb
  rcases hb.lt_or_gt with lo|hi
  · simpa only [neg_smul,smul_neg,neg_neg] using pos minus (neg_pos.mpr lo)
  exact pos plus hi

variable {W : Submodule ℝ E} {U : Set W}

/-- A corner supplies the local countability for free. We use only
the existence of an open cone of normals supporting the same point. -/
theorem HomotheticEnds.of_corner (sh : HomotheticEnds Q e U)
    {x : X₂} (hx : x ∈ Prod.fst '' (e '' Q))
    (corner : (interior {w | supportsAt (Prod.fst '' (e '' Q)) x w}).Nonempty) :
    CountableScales Q e U := by
  let hit (z : ℝ) :=
    let v := unit2 0 + z • unit2 1
    supportsAt (Prod.fst '' (e '' Q)) x v ∨
      supportsAt (Prod.fst '' (e '' Q)) x (-v)
  have hits : ∃ᶠ z in residual ℝ, hit z := by
    intro avoid
    have d : Dense {w | ¬ supportsAt (Prod.fst '' (e '' Q)) x w} := by
      refine dense_normals (dense_of_mem_residual avoid) ?_
      intro z hz b hb sup
      apply hz
      rcases hb.lt_or_gt with lo | hi
      · right
        intro y hy
        rw [inner_neg_left,inner_neg_left,neg_le_neg_iff]
        have le := sup y hy
        rw [real_inner_smul_left,real_inner_smul_left] at le
        exact le_of_not_gt fun h => le.not_gt (mul_lt_mul_of_neg_left h lo)
      left
      intro y hy
      have le := sup y hy
      rw [real_inner_smul_left,real_inner_smul_left] at le
      exact (mul_le_mul_iff_right₀ hi).mp le
    obtain ⟨w,hw⟩ := corner
    obtain ⟨v,hv,bad⟩ := mem_closure_iff.mp (d w) _ isOpen_interior hw
    exact bad (interior_subset hv)
  have at_x {v : X₂} {s : ℝ} (sup : supportsAt (Prod.fst '' (e '' Q)) x v)
      (copy : HasScale Q e U v s) :
      ∃ t, sec4 (e '' Q) x = (fun y => y-t) '' scaleModel e U s := by
    obtain ⟨y,t,hy,face,eq⟩ := copy.2
    exact ⟨t,by rw [face x hx (sup y hy),eq]⟩
  have reuse {v : X₂} {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) {t : X₄}
      (eq : sec4 (e '' Q) x = (fun y => y-t) '' scaleModel e U r)
      (sup : supportsAt (Prod.fst '' (e '' Q)) x v)
      (one : ∃ s, HasScale Q e U v s) : HasScale Q e U v r := by
    obtain ⟨_,_,y,_,hy,face,_⟩ := one
    have un := face x hx (sup y hy)
    exact ⟨hr,x,t,hx,un.symm ▸ face,eq⟩
  have both := hits.and_eventually sh
  obtain ⟨z,hz,⟨r,pr⟩,⟨s,ps⟩⟩ := both.exists
  have one : ∃ r ∈ Ioc (0:ℝ) 1, ∃ t, sec4 (e '' Q) x =
      (fun y => y-t) '' scaleModel e U r := by
    rcases hz with h|h
    · exact ⟨r,pr.1,at_x h pr⟩
    exact ⟨s,ps.1,at_x h ps⟩
  obtain ⟨a,ha,t,eq⟩ := one
  refine ⟨sh,{a},countable_singleton _,both.mono ?_⟩
  rintro w ⟨hw,f,g⟩
  refine ⟨a,rfl,?_⟩
  exact Or.imp (fun h => reuse ha eq h f) (fun h => reuse ha eq h g) hw

end Matheron.Boundary
