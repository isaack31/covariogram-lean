import SegmentRows

/-! The section at a tracked point is an affine image of the
four-dimensional fibre. The translation includes the centre of the
first rod and leaves the second plot in its own coordinates. -/
open Set Filter MeasureTheory Matheron.Contact Matheron.Liu Matheron.Boundary
  Matheron.Boundary.Endpoint Matheron.Mean
open scoped Topology Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "W" => (X₂ →L[ℝ] ℂ)
local notation "Coords" => ((X₂ × X₂) × X₂)
variable {φ : E ≃L[ℝ] Coords} {K L P Q : Set E} {p q : E}
    {f g : V → ℂ} {a b : BaseContact K} {d l : ℕ} {k : ℕ → ℕ}
    {I J : Set (X₂ × X₂)} {F : Family I} {G : Family J}

theorem section_mem (i : F.idx) (z : X₂ × X₂) :
    z ∈ verticalSum J (F.sets i) ↔
      ((F.point i,z.1),z.2+F.shift i) ∈ jointBody I J := by
  obtain ⟨x,y⟩ := z
  constructor
  · rintro ⟨⟨u,v⟩,h,_,⟨t,ht,rfl⟩,eq⟩
    change (u+0,v+t) = (x,y) at eq
    rw [add_zero] at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have mem : t+F.shift i ∈ sliceAt I (F.point i) := by
      rw [F.section_eq]
      exact ⟨t,ht,F.shift i,rfl,rfl⟩
    exact ⟨((F.point i,t+F.shift i),(u,v)),⟨mem,h⟩,Prod.ext rfl (add_assoc _ _ _).symm⟩
  rintro ⟨⟨⟨u,t⟩,v,w⟩,⟨ht,hw⟩,eq⟩
  change ((u,v),w+t) = ((F.point i,x),y+F.shift i) at eq
  obtain ⟨eq',sum⟩ := Prod.mk.inj eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq'
  change t ∈ sliceAt I (F.point i) at ht
  rw [F.section_eq] at ht
  obtain ⟨z,hz,_,rfl,rfl⟩ := ht
  rw [← add_assoc] at sum
  refine ⟨(v,w),hw,_,⟨z,hz,rfl⟩,?_⟩
  exact Prod.ext (add_zero _) (add_right_cancel sum)

theorem section_chart (chart : Chart K I J φ (p+q)) (i : F.idx)
    (ma : ∀ z, (a.frame z).1 = rowMap φ z)
    (loc : a.x - rowMap φ (p+q) = F.point i) :
    ∃ (e : Y ≃L[ℝ] (X₂ × X₂)) (r : X₂ × X₂),
      verticalSum J (F.sets i) = (fun y => e y - r) '' sec4 (a.frame '' K) a.x ∧
      ∀ y, e y = (colMap φ (a.frame.symm (0,y)),fibreMap φ (a.frame.symm (0,y))) := by
  let R := (colMap φ).prod (fibreMap φ)
  let A := R.comp (a.frame.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ X₂ Y))
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).2
    intro y h
    let x := a.frame.symm (0,y)
    have col : R x = 0 := h
    have row : rowMap φ x = 0 := by rw [← ma]; simp [x]
    have z : x = 0 := φ.injective (by
      rw [map_zero]
      have u := congrArg Prod.fst col
      have v := congrArg Prod.snd col
      exact Prod.ext (Prod.ext row u) v)
    have pair : (0,y) = (0:X₂ × Y) := by
      rw [← a.frame.apply_symm_apply (0,y)]
      exact (congrArg a.frame z).trans (map_zero _)
    exact congrArg Prod.snd pair
  let e := (LinearEquiv.ofInjectiveOfFinrankEq A inj (by simp [Module.finrank_prod])).toContinuousLinearEquiv
  let u := p+q
  let r := R (u - a.frame.symm (a.x,0)) + (0,F.shift i)
  have link (y : Y) : e y - r = R (a.frame.symm (a.x,y) - u) - (0,F.shift i) := by
    change R (a.frame.symm (0,y)) - (R (u - a.frame.symm (a.x,0)) + (0,F.shift i)) = _
    rw [← sub_sub,← map_sub,sub_sub_eq_add_sub,← map_add]
    simp
  refine ⟨e,r,?_,fun _ => rfl⟩
  ext z
  rw [section_mem,chart]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,eq⟩
    have first : (a.frame x).1 = a.x := by
      have projected : rowMap φ x - rowMap φ (p+q) = F.point i :=
        congrArg (fun t => t.1.1) eq
      rw [ma]
      exact sub_left_inj.mp (projected.trans loc.symm)
    have pair : (a.x,(a.frame x).2) = a.frame x := Prod.ext first.symm rfl
    refine ⟨(a.frame x).2,⟨x,hx,pair.symm⟩,?_⟩
    dsimp only
    rw [link,pair,a.frame.symm_apply_apply,map_sub]
    have last : R x - R u = (z.1,z.2+F.shift i) := congrArg (fun t => (t.1.2,t.2)) eq
    rw [last]
    exact Prod.ext (sub_zero _) (add_sub_cancel_right _ _)
  rintro ⟨y,⟨x,hx,eq⟩,rfl⟩
  refine ⟨_,⟨x,hx,rfl⟩,?_⟩
  dsimp only
  rw [link,← eq,a.frame.symm_apply_apply,map_sub]
  have first : rowMap φ x - rowMap φ (p+q) = F.point i := by rw [← ma,eq]; exact loc
  have id : R x - R u = ((R x - R u - (0,F.shift i)).1,
      (R x - R u - (0,F.shift i)).2 + F.shift i) := by simp; rfl
  have s := congrArg Prod.fst id
  have t := congrArg Prod.snd id
  exact Prod.ext (Prod.ext first s) t

end Matheron.DoubleTilt
