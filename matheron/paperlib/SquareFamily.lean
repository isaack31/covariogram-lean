import SquareProduct

open Set Module
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base}

def planeSection (P : Set E₆) (p z : E₆ →ₗ[ℝ] Base) (x : Base) :=
  z '' {u | u ∈ P ∧ p u = x}

def height : Base →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ

theorem planeSection_neg (x : Base) :
    planeSection (-P) p z x = -planeSection P p z (-x) := by
  unfold planeSection
  rw [← image_neg]
  congr 1
  ext w
  simp

/-- Identify the vertical intervals after projecting the common plane to a line. -/
theorem intervals_of_height {F : Profile} {h : ℝ} (base : p '' P = F.D)
    (sec : ∀ x ∈ F.D, height '' planeSection P p z x =
      Icc (F.c x - h - 2*F.r x) (F.c x + h + 2*F.r x)) :
    F.Intervals ((p.prod (height.comp z)) '' P) h := by
  intro x
  have e : slice ((p.prod (height.comp z)) '' P) x = height '' planeSection P p z x := by
    ext y
    constructor
    · rintro ⟨u,hu,eq⟩
      exact ⟨_,⟨u,⟨hu,congrArg Prod.fst eq⟩,rfl⟩,congrArg Prod.snd eq⟩
    · rintro ⟨_,⟨u,⟨hu,rfl⟩,rfl⟩,rfl⟩
      exact ⟨u,hu,rfl⟩
  rw [e]
  split
  next hx => exact sec x hx
  next hx =>
    apply eq_empty_of_forall_notMem
    rintro y ⟨_,⟨u,⟨hu,rfl⟩,_⟩,_⟩
    exact hx (base ▸ mem_image_of_mem p hu)

/-- Coordinates on a single summand. M is fixed and symmetric about
zero. Taking M = {0} gives homothetic parallelograms, including points. -/
structure Family (P : Set E₆) (p z : E₆ →ₗ[ℝ] Base) where
  data : Profile
  base : p '' P = data.D
  M : Set Base
  k : IsCompact M
  v : Convex ℝ M
  n : M.Nonempty
  sym : -M = M
  sections : ∀ x ∈ data.D, ∃ d : Base, height d = data.c x ∧
    planeSection P p z x = {d} + (M + box (data.r x))

private theorem opposite_box (r) : -box r = box r := by
  ext x
  simp [box]

def Family.neg (H : Family Q q z) : Family (-Q) q z where
  data := H.data.opp
  base := by rw [image_neg,H.base];rfl
  M := H.M
  k := H.k
  v := H.v
  n := H.n
  sym := H.sym
  sections := by
    intro x hx
    obtain ⟨d,h,e⟩ := H.sections (-x) hx
    refine ⟨-d,by rw [map_neg,h];rfl,?_⟩
    rw [planeSection_neg,e,neg_add,neg_add,H.sym,opposite_box,neg_singleton]
    rfl

private theorem height_box (r : ℝ) :
    height '' box r = Icc (-(2*r)) (2*r) := by
  ext x
  constructor
  · rintro ⟨⟨a,b⟩,⟨⟨la,ha⟩,⟨lb,hb⟩⟩,rfl⟩
    change -(2*r) ≤ a+b ∧ a+b ≤ 2*r
    change -r ≤ a at la
    change -r ≤ b at lb
    change a ≤ r at ha
    change b ≤ r at hb
    constructor <;> linarith
  · intro hx
    obtain ⟨l,u⟩ := mem_Icc.mp hx
    have h : x/2 ∈ Icc (-r) r := ⟨by linarith,by linarith⟩
    exact ⟨(x/2,x/2),⟨h,h⟩, show x/2+x/2=x by ring⟩

private theorem height_fixed {M : Set Base} (k : IsCompact M) (v : Convex ℝ M)
    (n : M.Nonempty) (s : -M = M) :
    ∃ h : ℝ, 0 ≤ h ∧ height '' M = Icc (-h) h := by
  obtain ⟨h,hh,le⟩ := (k.image height.continuous_of_finiteDimensional).exists_isMaxOn
    (n.image _) continuous_id.continuousOn
  have neg (x) (hx : x ∈ height '' M) : -x ∈ height '' M := by
    rw [← s,image_neg]
    exact neg_mem_neg.mpr hx
  have lo : -h ≤ h := le (neg h hh)
  refine ⟨h,by linarith,Subset.antisymm ?_
    ((v.linear_image height).isPreconnected.ordConnected.out (neg h hh) hh)⟩
  intro x hx
  exact ⟨by have : -x ≤ h := le (neg x hx);linarith,le hx⟩

theorem height_boxes {M : Set Base} (k : IsCompact M) (v : Convex ℝ M)
    (n : M.Nonempty) (s : -M = M) :
    ∃ h : ℝ, 0 ≤ h ∧ ∀ d : Base, ∀ r : ℝ, 0 ≤ r →
      height '' ({d} + (M + box r)) = Icc (height d - h - 2*r) (height d + h + 2*r) := by
  obtain ⟨h,hh,he⟩ := height_fixed k v n s
  refine ⟨h,hh,fun d r hr => ?_⟩
  rw [image_add,image_singleton,image_add,he,height_box,
    Icc_add_Icc (by linarith) (by linarith), ← Icc_self (height d), Icc_add_Icc le_rfl (by linarith)]
  congr 1 <;> ring

theorem Family.intervals (H : Family P p z) :
    ∃ h : ℝ, 0 ≤ h ∧ H.data.Intervals ((p.prod (height.comp z)) '' P) h := by
  obtain ⟨h,hh,he⟩ := height_boxes H.k H.v H.n H.sym
  refine ⟨h,hh,intervals_of_height H.base ?_⟩
  intro x hx
  obtain ⟨d,hd,j⟩ := H.sections x hx
  rw [j, he d _ (H.data.pos x hx), hd]

end Matheron.Fibre.Modes
