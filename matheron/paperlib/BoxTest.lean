import BoxEdge
import BoxPair
import LineContacts
import RectangleZero

/-! A horizontal segment forces every annihilating law to live on
the horizontal edges. Duality then gives one paired test dominating
the middle strip up to an arbitrarily small error. -/
open Set MeasureTheory Filter Matheron.Boundary Matheron.Liu
open scoped Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt.Rectangles
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {J : Set (X × W)} {T C : Set W} {u : X} {s d v : W} {a b p ε : ℝ}

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
private theorem rod_ends (e : W ≃L[ℝ] (ℝ × ℝ)) (pp : 0 < p)
    (hc : (fun z => e (z+v)) '' C = box p 0) :
    ∃ x ∈ C, ∃ y ∈ C, (e x).1 ≠ (e y).1 ∧ (e x).2 = (e y).2 := by
  have endPt (z : ℝ) (hz : z ∈ Icc (-p) p) : ∃ w ∈ C, e (w+v) = (z,0) := by
    change (z,0) ∈ (fun w => e (w+v)) '' C
    rw [hc]
    exact ⟨hz,by simp⟩
  obtain ⟨x,hx,ex⟩ := endPt p ⟨neg_le_self pp.le,le_rfl⟩
  obtain ⟨y,hy,ey⟩ := endPt 0 ⟨neg_nonpos.mpr pp.le,pp.le⟩
  rw [map_add,Prod.ext_iff,Prod.fst_add,Prod.snd_add] at ex ey
  refine ⟨x,hx,y,hy,fun eq => ?_,add_right_cancel (ex.2.trans ey.2.symm)⟩
  exact pp.ne' (ex.1.symm.trans ((congrArg (· + (e v).1) eq).trans ey.1))

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
private theorem thick_box (e : W ≃L[ℝ] (ℝ × ℝ)) (pa : 0 < a) (pb : 0 < b) (pp : 0 < p)
    (ht : e '' T = box a b) (hc : (fun z => e (z+v)) '' C = box p 0) :
    (fun z => e (z+v)) '' (T+C) = box (a+p) b := by
  have add : (fun z => e (z+v)) '' (T+C) = e '' T + (fun z => e (z+v)) '' C := by
    ext z
    constructor
    · rintro ⟨_,⟨t,tT,c,cC,rfl⟩,rfl⟩
      exact ⟨_,⟨t,tT,rfl⟩,_,⟨c,cC,rfl⟩,by simp only [map_add,add_assoc]⟩
    rintro ⟨_,⟨t,tT,rfl⟩,_,⟨c,cC,rfl⟩,rfl⟩
    exact ⟨_,⟨t,tT,c,cC,rfl⟩,by simp only [map_add,add_assoc]⟩
  rw [add,ht,hc,box,box,box,prod_add_prod_comm,
    Icc_add_Icc (neg_le_self pa.le) (neg_le_self pp.le),
    Icc_add_Icc (neg_le_self pb.le) (neg_le_self (le_refl 0))]
  simp [add_comm (-p)]

def strip (b ε y : ℝ) := max 0 (2 * (b - |y|) / b) - ε

theorem strip_test (e : W ≃L[ℝ] (ℝ × ℝ)) (pa : 0 < a) (pb : 0 < b) (pp : 0 < p)
    (ht : e '' T = box a b) (hc : (fun z => e (z+v)) '' C = box p 0)
    (base : Body (Prod.fst '' J)) (k : IsCompact J)
    (kt : IsCompact (T+C)) (nt : (T+C).Nonempty)
    (lines : LineCancellations C J) (all : fits J (T+C))
    (plus : tightFace J (T+C) u s) (minus : tightFace J (T+C) (-u) d)
    (mass : ∀ w, detectable J (T+C) w) (pos : 0 < ε) :
    ∃ g, PairedTest J (T+C) u s d g ∧
      ∀ z ∈ frontier (T+C), strip b ε (e (z+v)).2 < g z := by
  apply shell_majorant base k kt nt all plus minus (mass _) (mass _)
    (h := fun z => strip b ε (e (z+v)).2) (by unfold strip; fun_prop)
  intro μ prob law
  have edge : ∀ᵐ z : ↥(frontier (T+C)) ∂μ, |(e ((z : W)+v)).2| = b := by
    apply box_edges kt e v (add_pos pa pp) pb (thick_box e pa pb pp ht hc) (rod_ends e pp hc)
    intro ξ sep
    obtain ⟨z,hz⟩ := lines u _ s d kt all plus minus ξ sep
    exact ⟨z,hz.template_zero base k kt all plus minus,
      hz.integral_zero base k kt all plus minus law⟩
  refine lt_of_eq_of_lt (integral_congr_ae (g := fun _ => -ε) ?_) ?_
  · filter_upwards [edge] with z hz
    dsimp only [strip]
    rw [hz]; simp
  simp [pos]

/-- The strip follows the contained copy, whereas the test follows the
contact face. The estimate holds for every admissible translation. -/
theorem strip_lower (e : W ≃L[ℝ] (ℝ × ℝ)) (pb : 0 < b)
    (base : Body (Prod.fst '' J)) (k : IsCompact J)
    (kt : IsCompact T) (nt : T.Nonempty)
    (face : tightFace J T u s) {g : W → ℝ} (cg : Continuous g)
    (zero : ∀ r : W, (∫ z in shifted T r, g (z+s)) = 0)
    (high : ∀ z ∈ frontier T, strip b ε (e (z+v)).2 < g z) :
    ∃ a < base.support 0 u, ∀ x ∈ Prod.fst '' J, a < ⟪u,x⟫ →
    ∀ r : W, shifted T r ⊆ sliceAt J x →
      let S := sliceAt J x \ shifted T r
      volume.real {z ∈ S | |(e (z+r+v)).2| ≤ b/2} -
        ε * volume.real S ≤ sectionTest J s g x := by
  obtain ⟨a,ha,low⟩ := face.compare base k kt nt cg
    (h := fun z => strip b ε (e (z+v)).2) (by unfold strip; fun_prop) high
  refine ⟨a,ha,fun x hx ax r sub => ?_⟩
  let E := {z : W | |(e (z+r+v)).2| ≤ b/2}
  have me : MeasurableSet E := (isClosed_le (by fun_prop) continuous_const).measurableSet
  refine shell_middle k kt cg sub (zero r) me (ε := ε) (fun z hz => ?_)
  refine le_trans ?_ (low x hx ax r sub z hz)
  unfold strip
  refine sub_le_sub ?_ le_rfl
  by_cases mem : z ∈ E
  · rw [indicator_of_mem mem]
    apply le_max_of_le_right
    rw [le_div_iff₀ pb,one_mul]
    change |(e (z+r+v)).2| ≤ b/2 at mem
    linarith
  rw [indicator_of_notMem mem]
  exact le_max_left _ _

end Matheron.DoubleTilt.Rectangles
