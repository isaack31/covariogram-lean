import SquareFamily
import MeanCoordinates
import PaperLib.Geometry.Convex.MixedVolume.Polynomial

/-! Polynomiality of planar moments by extra interval coordinates.
Each new interval has length 2 or 2 + height. Taking signed differences
independently in each coordinate recovers a power of the height. -/
open Set MeasureTheory Module
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes

/-- Centred body in coordinates where its projection is [-2,2]. -/
structure Shape (C : Set Base) : Prop where
  compact : IsCompact C
  convex : Convex ℝ C
  origin : (0 : Base) ∈ interior C
  sym : -C = C
  range : height '' C = Icc (-2) 2

namespace Lift
variable {n : ℕ} {C D : Set Base} {r s : ℝ}

abbrev Aux (n : ℕ) := Fin n → ℝ
abbrev Space (n : ℕ) := Base × Aux n
abbrev Signs (n : ℕ) := Fin n → Bool

def top (b : Signs n) (r : ℝ) (x : Base) : Aux n :=
  fun i => 2*r + if b i then height x else 0

def tower (b : Signs n) (r : ℝ) (C : Set Base) : Set (Space n) :=
  {p | p.1 ∈ C ∧ p.2 ∈ Icc 0 (top b r p.1)}

theorem pos (b : Signs n) (c : Shape C) {x : Base} (hx : x ∈ C) : 0 ≤ top b 1 x := by
  have a : height x ∈ Icc (-2) 2 := c.range ▸ mem_image_of_mem height hx
  intro i
  change 0 ≤ 2*1 + if b i then height x else 0
  split <;> linarith [a.1]

theorem top_add (b : Signs n) (r s : ℝ) (x y : Base) :
    top b (r+s) (r • x + s • y) = r • top b 1 x + s • top b 1 y := by
  funext i
  simp only [top,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split <;> ring

private theorem boxes {u v : Aux n} (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Icc 0 (r • u + s • v) = r • Icc 0 u + s • Icc 0 v := by
  have scale {a : ℝ} {w : Aux n} (ha : 0 ≤ a) (hw : 0 ≤ w) :
      a • Icc (0 : Aux n) w = Icc 0 (a • w) := by
    rcases ha.eq_or_lt with h | h
    · subst a
      rw [zero_smul_set (nonempty_Icc.mpr hw), zero_smul, Icc_self]
      rfl
    exact ((OrderIso.smulRight h).image_Icc (0 : Aux n) w).trans
      (show Icc (a • (0 : Aux n)) (a • w) = _ by rw [smul_zero])
  rw [scale hr hu, scale hs hv]
  ext w
  constructor
  · rintro ⟨l,h⟩
    refine ⟨w ⊓ r • u, ⟨le_inf l (smul_nonneg hr hu), inf_le_right⟩,
      w - (w ⊓ r • u), ⟨sub_nonneg.mpr inf_le_left, ?_⟩, add_sub_cancel _ _⟩
    rw [sub_inf, sub_self]
    exact sup_le (smul_nonneg hs hv) (sub_le_iff_le_add'.mpr h)
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨add_nonneg ha.1 hb.1, add_le_add ha.2 hb.2⟩

theorem sum (b : Signs n) (c : Shape C) (d : Shape D) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    tower b (r+s) (r • C + s • D) = r • tower b 1 C + s • tower b 1 D := by
  ext ⟨x,w⟩
  constructor
  · rintro ⟨⟨_,⟨y,hy,rfl⟩,_,⟨z,hz,rfl⟩,e⟩,hw⟩
    change r • y + s • z = x at e
    subst x
    change w ∈ Icc 0 (top b (r+s) (r • y + s • z)) at hw
    rw [top_add,boxes (pos b c hy) (pos b d hz) hr hs] at hw
    obtain ⟨_,⟨a,ha,rfl⟩,_,⟨l,hl,rfl⟩,rfl⟩ := hw
    exact ⟨_,⟨(y,a),⟨hy,ha⟩,rfl⟩,_,⟨(z,l),⟨hz,hl⟩,rfl⟩,rfl⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,_,⟨z,hz,rfl⟩,e⟩
    rw [← e]
    refine ⟨⟨_,⟨y.1,hy.1,rfl⟩,_,⟨z.1,hz.1,rfl⟩,rfl⟩,?_⟩
    change r • y.2 + s • z.2 ∈ Icc 0 (top b (r+s) (r • y.1 + s • z.1))
    rw [top_add,boxes (pos b c hy.1) (pos b d hz.1) hr hs]
    exact ⟨_,⟨_,hy.2,rfl⟩,_,⟨_,hz.2,rfl⟩,rfl⟩

theorem body (b : Signs n) (c : Shape C) :
    IsCompact (tower b 1 C) ∧ Convex ℝ (tower b 1 C) ∧ (tower b 1 C).Nonempty := by
  have zero := interior_subset c.origin
  refine ⟨?_,?_,⟨(0,0),zero,le_rfl,pos b c zero⟩⟩
  · have cl : IsClosed (tower b 1 C) := by
      have u : Continuous (fun p : Space n => top b 1 p.1) := by
        apply continuous_pi
        intro i
        simp only [top]
        split
        · unfold height; fun_prop
        · exact continuous_const
      exact (c.compact.isClosed.preimage continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd u))
    apply (c.compact.prod (isCompact_Icc (a := (0 : Aux n)) (b := fun _ => 4))).of_isClosed_subset cl
    rintro p ⟨x,l,h⟩
    refine ⟨x,l,h.trans ?_⟩
    have a : height p.1 ∈ Icc (-2) 2 := c.range ▸ mem_image_of_mem height x
    intro i
    change 2*1 + (if b i then height p.1 else 0) ≤ (4:ℝ)
    split <;> linarith [a.2]
  · intro x hx y hy a d ha hd e
    refine ⟨c.convex hx.1 hy.1 ha hd e,?_⟩
    change a • x.2 + d • y.2 ∈ Icc 0 (top b 1 (a • x.1 + d • y.1))
    rw [← e,top_add,boxes (pos b c hx.1) (pos b c hy.1) ha hd]
    exact ⟨_,⟨_,hx.2,rfl⟩,_,⟨_,hy.2,rfl⟩,rfl⟩

end Lift
end Matheron.Fibre.Modes
