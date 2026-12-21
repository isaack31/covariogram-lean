import CentredGrid

/-! A planar corner supplies copies even if there are uncountably many
shapes elsewhere. Only regular contacts can obstruct countability. -/

open Set Filter Matheron.Boundary Matheron.Liu Matheron.Contact Matheron.Mean
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Z" => (E₆ →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)
local notation "Frame" => (E₆ ≃L[ℝ] (X × EuclideanSpace ℝ (Fin 4)))

namespace Family
variable {I : Set (X × X)} (F : Family I)

/-- Normalization keeps both orientations. -/
def signOf (b : ℝ) (hb : b ≠ 0) : Sign :=
  ⟨b / |b|,by rw [abs_div,abs_abs,div_self (abs_ne_zero.mpr hb)]⟩

def index (s : ℝ) (hs : s ∈ F.slopes) (b : ℝ) (hb : b ≠ 0) : F.idx :=
  (⟨s,hs⟩,signOf b hb)

theorem at_normal (s : ℝ) (hs : s ∈ F.slopes) (b : ℝ) (hb : b ≠ 0)
    {x : X} (hx : x ∈ base I) (sup : supportsAt (base I) x (b • ray s)) :
    x = F.point (F.index s hs b hb) := by
  apply (F.exposed _).2.2 x hx
  intro y hy
  have le := mul_le_mul_of_nonneg_left (sup y hy) (inv_nonneg.mpr (abs_nonneg b))
  change ⟪(b / |b|) • ray s,y⟫ ≤ ⟪(b / |b|) • ray s,x⟫
  rw [div_eq_inv_mul,← smul_smul]
  simpa only [real_inner_smul_left] using le

theorem peak (s : ℝ) (hs : s ∈ F.slopes) (b : ℝ) (hb : b ≠ 0) :
    strictPeak I (b • ray s) (F.point (F.index s hs b hb)) := by
  let i := F.index s hs b hb
  have sup : supportsAt (base I) (F.point i) (b • ray s) := by
    intro y hy
    have le := mul_le_mul_of_nonneg_left ((F.exposed i).2.1 y hy) (abs_nonneg b)
    rw [← real_inner_smul_left,← real_inner_smul_left,
      show |b| • normal i = b • ray s by
        change |b| • ((b / |b|) • ray s) = _
        rw [smul_smul,mul_div_cancel₀ _ (abs_ne_zero.mpr hb)]] at le
    exact le
  exact ⟨(F.exposed i).1,fun x hx le =>
    F.at_normal s hs b hb hx fun y hy => (sup y hy).trans le⟩

/-- All indices over the same base point use the same centred shape. -/
theorem corner_slopes {x : X} (corner : x ∈ corners (base I)) :
    ¬ (F.slope '' {i | F.point i = x}).Countable := by
  intro hc
  let U := F.slope '' {i | F.point i = x}
  have off : (⋂ t ∈ U, ({t}ᶜ : Set ℝ)) ∈ residual ℝ :=
    (countable_bInter_mem hc).mpr fun t _ => residual_of_dense_open
      isOpen_compl_singleton (dense_compl_singleton _)
  have miss : Dense {u | ¬ supportsAt (base I) x u} := by
    apply dense_normals (dense_of_mem_residual (inter_mem F.generic off))
    intro s hs b hb h
    exact mem_iInter₂.mp hs.2 s ⟨F.index s hs.1 b hb,
      (F.at_normal s hs.1 b hb corner.1 h).symm,rfl⟩ rfl
  obtain ⟨u,hit,avoid⟩ := miss.inter_open_nonempty _ isOpen_interior corner.2
  exact avoid (interior_subset hit)

/-- A single shape on infinitely many distinct slopes. -/
def Repeats := ∃ i, Recurs F.slope F.sets i

theorem repeats_at_corner (c : (corners (base I)).Nonempty) : F.Repeats := by
  obtain ⟨x,hx⟩ := c
  have inf : (F.slope '' {i | F.point i = x}).Infinite :=
    fun fin => F.corner_slopes hx fin.countable
  obtain ⟨_,i,hi,_⟩ := inf.nonempty
  refine ⟨i,inf.mono (image_mono ?_)⟩
  intro j hj
  exact congrArg (fun C : Figure => (C : Set X)) (F.same j i
    ((show F.point j = x from hj).trans (show F.point i = x from hi).symm))

theorem repeats_of_countable (h : (range F.sets).Countable) : F.Repeats :=
  exists_recurs F.many h

/-- The nonregular contacts yield at most countably many shapes,
irrespective of any regularity of the section map. -/
theorem countable_irregular :
    (F.sets '' {i | ¬ regularContact (base I) (F.point i) (normal i)}).Countable := by
  let T := {i : F.idx | ¬ regularContact (base I) (F.point i) (normal i)}
  have sub : F.point '' T ⊆ corners (base I) := by
    rintro _ ⟨i,hi,rfl⟩
    exact corner_of_irregular i.2.ne (F.exposed i).1 (F.exposed i).2.1 hi
  let lift (u : ↥(F.point '' T)) := u.property.choose
  have eq (u : ↥(F.point '' T)) : F.point (lift u) = u.val := u.property.choose_spec.2
  let : Countable ↥(F.point '' T) := ((countable_corners _).mono sub).to_subtype
  apply (countable_range (F.sets ∘ lift)).mono
  rintro _ ⟨i,hi,rfl⟩
  let u : ↥(F.point '' T) := ⟨F.point i,i,hi,rfl⟩
  exact ⟨u,congrArg (fun C : Figure => (C : Set X)) (F.same _ _ (eq u))⟩

theorem countable_iff_regular :
    (range F.sets).Countable ↔
      (F.sets '' {i | regularContact (base I) (F.point i) (normal i)}).Countable := by
  refine ⟨fun h => h.mono (image_subset_range _ _),fun h => ?_⟩
  apply (h.union F.countable_irregular).mono
  rintro _ ⟨i,rfl⟩
  by_cases r : regularContact (base I) (F.point i) (normal i)
  · exact Or.inl ⟨i,r,rfl⟩
  · exact Or.inr ⟨i,r,rfl⟩

end Family
end Matheron.DoubleTilt
