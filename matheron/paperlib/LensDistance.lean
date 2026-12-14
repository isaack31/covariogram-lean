import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.MetricSpace.HausdorffDistance
import LensContacts

open Set Metric MeasureTheory
open scoped Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : Set E}

private theorem nearest (k : IsCompact A) (b : Convex ℝ A) (ne : A.Nonempty) (x : E) :
    ∃ y ∈ A, infDist x A = dist x y ∧ ∀ z ∈ A, ⟪x-y,z-y⟫ ≤ 0 := by
  obtain ⟨y,hy,d⟩ := k.exists_infDist_eq_dist ne x
  refine ⟨y,hy,d,(norm_eq_iInf_iff_real_inner_le_zero b hy).mp ?_⟩
  simpa only [infDist_eq_iInf,dist_eq_norm] using d.symm

private theorem positive_width {n p q : E} (full : (interior A).Nonempty) (nz : n ≠ 0)
    (lo : ∀ y ∈ A, ⟪n,q⟫ ≤ ⟪n,y⟫) (hi : ∀ x ∈ A, ⟪n,x⟫ ≤ ⟪n,p⟫) :
    0 < ⟪n,p-q⟫ := by
  obtain ⟨x,hx⟩ := full
  have t : Filter.Tendsto (fun u : ℝ => x+u • n) (𝓝[>] 0) (𝓝 x) := by
    have d : Continuous (fun u : ℝ => x+u • n) := by fun_prop
    simpa using (d.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have a : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  have g : ∀ᶠ u : ℝ in 𝓝[>] 0, x+u • n ∈ A :=
    t.eventually (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨u,hu,mem⟩ := (a.and g).exists
  have j := hi _ mem
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at j
  rw [inner_sub_right]
  have pos := mul_pos (show 0 < u from hu) (sq_pos_of_pos (norm_pos_iff.mpr nz))
  linarith only [pos,j,lo x (interior_subset hx)]

/-- At a point farthest from the reflected set, the projection vector n
maps the entire upper contact face into the lower one by x ↦ n-x. -/
private theorem contact_faces (k : IsCompact A) (b : Convex ℝ A) (ne : A.Nonempty)
    {p : E} (high : ∀ x ∈ A, infDist (-x) A ≤ infDist (-p) A) :
    ∃ q ∈ A, let n := p+q
             (∀ y ∈ A, ⟪n,q⟫ ≤ ⟪n,y⟫) ∧
             (∀ x ∈ A, ⟪n,x⟫ ≤ ⟪n,p⟫) ∧
             ∀ x ∈ A, ⟪n,x⟫ = ⟪n,p⟫ → n-x ∈ A := by
  obtain ⟨q,hq,d,proj⟩ := nearest k b ne (-p)
  let n := p+q
  have lo (y) (hy : y ∈ A) : ⟪n,q⟫ ≤ ⟪n,y⟫ := by
    have t := proj y hy
    rw [show -p-q = -n by unfold n;abel,inner_neg_left,inner_sub_right] at t
    linarith
  have bound (x) (hx : x ∈ A) :
      ∃ y ∈ A, ‖n-(x+y)‖^2 ≤ 2*(⟪n,p⟫-⟪n,x⟫) := by
    obtain ⟨y,hy,e⟩ := k.exists_infDist_eq_dist ne (-x)
    have t := high x hx
    rw [e,d,dist_eq_norm,dist_eq_norm,show -x-y = -(x+y) by abel,
      show -p-q = -n by unfold n;abel,norm_neg,norm_neg] at t
    have en : ‖n‖^2 = ⟪n,p⟫+⟪n,q⟫ := by rw [← inner_add_right,← real_inner_self_eq_norm_sq]
    refine ⟨y,hy,?_⟩
    rw [norm_sub_sq_real,inner_add_right]
    linarith only [en,lo y hy,pow_le_pow_left₀ (norm_nonneg _) t 2]
  refine ⟨q,hq,lo,?_,?_⟩
  · intro x hx
    obtain ⟨y,_,i⟩ := bound x hx
    change ⟪n,x⟫ ≤ ⟪n,p⟫
    linarith [sq_nonneg ‖n-(x+y)‖]
  · intro x hx eq
    obtain ⟨y,hy,i⟩ := bound x hx
    change ⟪n,x⟫ = ⟪n,p⟫ at eq
    rw [eq,sub_self,mul_zero] at i
    have z := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm i (sq_nonneg _)))
    change n-x ∈ A
    rwa [sub_eq_zero.mp z,add_sub_cancel_left]

/-- A compact convex body is symmetric about zero if each displacement
is realized by two points equidistant from zero. No smoothness or
finite-dimensionality assumption enters this geometric implication. -/
theorem symmetric_of_equal_chords (k : IsCompact A) (b : Convex ℝ A)
    (full : (interior A).Nonempty)
    (chord : ∀ v ∈ A-A, ∃ x ∈ A, x-v ∈ A ∧ ‖x‖ = ‖x-v‖) : -A = A := by
  have ne := full.mono interior_subset
  obtain ⟨p,hp,high⟩ := k.exists_isMaxOn ne
    ((continuous_infDist_pt A).comp continuous_neg).continuousOn
  obtain ⟨q,hq,lo,hi,face⟩ := contact_faces k b ne (p := p) (fun x hx => high hx)
  let n := p+q
  by_cases z : n = 0
  · have cl (x) (hx : x ∈ A) : -x ∈ A := by
      have l := face x hx (by change ⟪n,x⟫ = ⟪n,p⟫;simp [z])
      change n-x ∈ A at l
      simpa [z] using l
    exact Set.ext fun x => ⟨fun h => neg_neg x ▸ cl (-x) h,cl x⟩
  let T := (A-A) ∩ {v | ⟪n,v⟫ = ⟪n,p-q⟫}
  have nt : T.Nonempty := ⟨p-q,⟨p,hp,q,hq,rfl⟩,rfl⟩
  have kt : IsCompact T := by
    have d : IsCompact (A-A) := by rw [sub_eq_add_neg];exact k.add k.neg
    exact d.inter_right (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  have bt : Convex ℝ T :=
    (b.sub b).inter ((convex_singleton ⟪n,p-q⟫).linear_preimage (innerSL ℝ n).toLinearMap)
  obtain ⟨v,hv,_,proj⟩ := nearest kt bt nt 0
  obtain ⟨x,hx,hy,e⟩ := chord v hv.1
  have ev : ⟪n,v⟫ = ⟪n,p-q⟫ := hv.2
  have i : ⟪n,x⟫ = ⟪n,p⟫ := by
    have m : ⟪n,q⟫ ≤ ⟪n,x-v⟫ := lo _ hy
    rw [inner_sub_right] at m ev
    exact le_antisymm (hi x hx) (by linarith)
  have h : x-(n-x) ∈ T := by
    refine ⟨⟨x,hx,n-x,face x hx i,rfl⟩,?_⟩
    change ⟪n,x-(n-x)⟫ = ⟪n,p-q⟫
    have nn : ⟪n,n⟫ = ⟪n,p⟫+⟪n,q⟫ := inner_add_right n p q
    simp only [inner_sub_right,i,nn]
    ring
  have j := proj _ h
  rw [zero_sub,inner_neg_left,inner_sub_right,inner_sub_right,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_comm x v,real_inner_comm n v] at j
  have norm := norm_sub_sq_real x v
  rw [← e] at norm
  have pos := positive_width full (n := n) (p := p) (q := q) z lo hi
  exfalso
  linarith only [norm,j,ev,pos]

end Matheron.Fibre.Modes.Horizontal
