import ContactSegments
import JointWeights
import LevelNormals

/-! Unique endpoints for the two convolutions. The first normal
exposes a fibre and the second one is transverse to its segment. -/
open Set MeasureTheory Filter Matheron.Contact Matheron.DoubleTilt
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.Boundary.Endpoint
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "P" => ((X × X) × ℝ)
variable {J : Set (X × X)} {m u c b d y z z' : X}

theorem param {x : X} : x ∈ rod b ↔ ∃ r ∈ Icc (-1:ℝ) 1, r • b = x := by
  constructor
  · rintro ⟨s,t,ps,pt,eq,rfl⟩
    exact ⟨t-s,⟨by linarith,by linarith⟩,by module⟩
  rintro ⟨r,⟨l,h⟩,rfl⟩
  exact ⟨(1-r)/2,(1+r)/2,by linarith,by linarith,by ring,by module⟩

def Tip (u b z : X) : Prop :=
  z ∈ rod b ∧ ∀ x ∈ rod b, ⟪u,x⟫ ≤ ⟪u,z⟫ ∧ (⟪u,z⟫ ≤ ⟪u,x⟫ → x = z)

theorem tip (nz : ⟪u,b⟫ ≠ 0) : ∃ z, Tip u b z := by
  rcases lt_or_gt_of_ne nz with h|h
  · refine ⟨(-1:ℝ) • b,param.mpr ⟨-1,⟨le_rfl,by norm_num⟩,rfl⟩,fun x hx => ?_⟩
    obtain ⟨r,hr,rfl⟩ := param.mp hx
    rw [real_inner_smul_right,real_inner_smul_right]
    refine ⟨mul_le_mul_of_nonpos_right hr.1 h.le,fun eq => ?_⟩
    have le : r ≤ -1 := by
      by_contra! gt
      exact eq.not_gt (mul_lt_mul_of_neg_right gt h)
    rw [le_antisymm le hr.1]
  refine ⟨(1:ℝ) • b,param.mpr ⟨1,⟨by norm_num,le_rfl⟩,rfl⟩,fun x hx => ?_⟩
  obtain ⟨r,hr,rfl⟩ := param.mp hx
  rw [real_inner_smul_right,real_inner_smul_right]
  refine ⟨mul_le_mul_of_nonneg_right hr.2 h.le,fun eq => ?_⟩
  rw [le_antisymm hr.2 ((mul_le_mul_iff_left₀ h).mp eq)]

structure RodContact (J : Set (X × X)) (m y c b : X) : Prop where
  mem : y ∈ base J
  top : supportsAt (base J) y m
  unique : ∀ a ∈ base J, supportsAt (base J) a m → a = y
  shape : sliceAt J y = rod b + {c}
  nonzero : b ≠ 0

theorem RodContact.two (hit : RodContact J m y c b) : (sliceAt J y).Nontrivial := by
  rw [hit.shape]
  refine ⟨-b+c,⟨-b,left_mem_segment ℝ (-b) b,c,rfl,rfl⟩,
    b+c,⟨b,right_mem_segment ℝ (-b) b,c,rfl,rfl⟩,fun eq => hit.nonzero ?_⟩
  ext j
  have he := congrArg (fun x : X => x j) (add_right_cancel eq)
  change -(b j) = b j at he
  change b j = 0
  linarith

def sumAt (c d : X) (p : P) := (p.1.2 + -c) + p.2 • d

theorem RodContact.extreme (hit : RodContact J m y c b) (first : Tip u b z)
    (second : Tip u d z') :
    ∃ p ∈ J ×ˢ Icc (-1:ℝ) 1, sumAt c d p = z+z' ∧
      (∀ a ∈ J ×ˢ Icc (-1:ℝ) 1, ⟪m,a.1.1⟫ ≤ ⟪m,p.1.1⟫) ∧
      ∀ a ∈ J ×ˢ Icc (-1:ℝ) 1, ⟪m,a.1.1⟫ = ⟪m,p.1.1⟫ →
        ⟪u,z+z'⟫ ≤ ⟪u,sumAt c d a⟫ → sumAt c d a = z+z' := by
  obtain ⟨t,ht,eq⟩ := param.mp second.1
  have inside : z+c ∈ sliceAt J y := by rw [hit.shape]; exact ⟨_,first.1,_,rfl,rfl⟩
  refine ⟨((y,z+c),t),⟨inside,ht⟩,by simp [sumAt,eq],fun a ha =>
    hit.top _ ⟨_,ha.1,rfl⟩,?_⟩
  rintro ⟨⟨x,w⟩,s⟩ ⟨hx,hs⟩ eq' high
  change ⟪m,x⟫ = ⟪m,y⟫ at eq'
  have same := hit.unique x ⟨_,hx,rfl⟩ (fun a ha => (hit.top a ha).trans_eq eq'.symm)
  subst x
  change w ∈ sliceAt J y at hx
  rw [hit.shape] at hx
  obtain ⟨v,hv,_,rfl,rfl⟩ := hx
  obtain ⟨l,hl⟩ := first.2 _ hv
  obtain ⟨r,hr⟩ := second.2 _ (param.mpr ⟨s,hs,rfl⟩)
  simp only [sumAt,add_neg_cancel_right,inner_add_right] at high
  simp only [sumAt,add_neg_cancel_right,hl (by linarith),hr (by linarith)]

end Matheron.Boundary.Endpoint
