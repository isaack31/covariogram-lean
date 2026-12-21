import SupportPlane
import PolygonChord
import GenericContacts
import GenericVolume

/-! Three pairs of exposed points suffice to choose a single direction
for all frequencies. Their signed projections cannot all lie in one
arithmetic progression for a generic direction. -/
open Set Filter Matheron.Boundary Matheron.Liu Matheron.DoubleTilt Matheron.FourRays
open scoped RealInnerProductSpace Pointwise Topology
noncomputable section
namespace Matheron.Profile
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {S : Set X} {p q w : X}

def StrictPeak (S : Set X) (p : X) : Prop :=
  p ∈ S ∧ ∃ n : X, ∀ z ∈ S, z ≠ p → ⟪n,z⟫ < ⟪n,p⟫

private theorem peak_outside (body : Body S) (sym : -S = S) (bad : ¬ FourHull S)
    (hp : p ∈ S) (hq : q ∈ S) :
    ∃ z, StrictPeak S z ∧ z ∉ ({p,q,-p,-q} : Set X) := by
  let D : Set X := {p,q,-p,-q}
  have fin : D.Finite := by simp [D]
  by_contra! all
  have den : Dense {u | hitsLevel S D u} := by
    apply dense_normals (dense_of_mem_residual (generic_exposed body))
    intro r hr b nb
    obtain ⟨x,hx,maxi,unique⟩ := hr b nb
    let u := b • (unit2 0 + r • unit2 1)
    have eq : ⟪u,x⟫ = body.support 0 u := by
      obtain ⟨y,hy,e,h⟩ := body.max_support 0 u
      change _ = supportValue S 0 u
      rw [e,sub_zero]
      exact le_antisymm (by simpa only [sub_zero] using h x hx) (maxi y hy)
    refine ⟨x,all x ⟨hx,u,?_⟩,maxi⟩
    exact fun y hy ne => (maxi y hy).lt_of_ne fun e => ne (unique y hy (e.trans eq))
  have neg {x : X} (hx : x ∈ S) : -x ∈ S := by rw [← sym]; exact neg_mem_neg.mpr hx
  have sub : D ⊆ S := by
    intro z hz
    simp only [D,mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact hp
    · exact hq
    · exact neg hp
    exact neg hq
  refine bad ⟨p,q,Subset.antisymm ?_ (convexHull_min sub body.convex)⟩
  intro z hz
  by_contra out
  obtain ⟨l,c,lt,gt⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ D)
    (fin.isClosed_convexHull ℝ) out
  let n := (InnerProductSpace.toDual ℝ X).symm l
  obtain ⟨x,hx,sup⟩ := (level_closed S fin.isCompact).closure_subset (den n)
  have no : l z ≤ l x := by
    simpa only [n,InnerProductSpace.toDual_symm_apply] using sup z hz
  exact no.not_gt ((lt x (subset_convexHull ℝ D hx)).trans gt)

private def side (p : X) (s : Bool) : X := if s then p else -p

private theorem side_peak (sym : -S = S) (hp : StrictPeak S p) (s : Bool) :
    StrictPeak S (side p s) := by
  cases s
  · obtain ⟨h,n,top⟩ := hp
    have neg {x : X} (hx : x ∈ S) : -x ∈ S := by rw [← sym]; exact neg_mem_neg.mpr hx
    change StrictPeak S (-p)
    refine ⟨neg h,-n,fun z hz ne => ?_⟩
    have cmp := top (-z) (neg hz) (fun e => ne (neg_eq_iff_eq_neg.mp e))
    rw [inner_neg_right] at cmp
    rw [inner_neg_left,inner_neg_left,inner_neg_right,neg_neg]
    exact cmp
  exact hp

private theorem side_ne (h : q ≠ p) (g : q ≠ -p) (s t : Bool) : side p s ≠ side q t := by
  cases s <;> cases t
  · exact fun eq => h (neg_injective eq).symm
  · exact g.symm
  · exact fun eq => g (neg_eq_iff_eq_neg.mp eq.symm)
  exact h.symm

private theorem not_aligned (hp : StrictPeak S p) (hq : StrictPeak S q) (hw : StrictPeak S w)
    (pq : p ≠ q) (pw : p ≠ w) (qw : q ≠ w) (t : ℝ) :
    t • (p-q) - (p-w) ≠ 0 := by
  intro eq
  have cmp (u : X) : t*(⟪u,p⟫-⟪u,q⟫) = ⟪u,p⟫-⟪u,w⟫ := by
    rw [← inner_sub_right,← real_inner_smul_right,sub_eq_zero.mp eq,inner_sub_right]
  obtain ⟨mp,a,ap⟩ := hp
  obtain ⟨mq,b,bq⟩ := hq
  obtain ⟨mw,c,cw⟩ := hw
  rcases le_or_gt t 0 with h|h
  · exact (sub_pos.mpr (ap w mw pw.symm)).not_ge
      ((cmp a).symm.trans_le (mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr (ap q mq pq.symm).le)))
  rcases le_or_gt t 1 with l|l
  · have m := mul_pos h (sub_pos.mpr (cw q mq qw))
    have n := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (cw p mp pw).le)
    linarith only [m,n,cmp c]
  have m := mul_pos (sub_pos.mpr l) (sub_pos.mpr (bq p mp pq))
  linarith only [m,cmp b,bq w mw qw.symm]

private theorem avoid {v : X} (nv : v ≠ 0) : ∀ᶠ u in residual X, ⟪u,v⟫ ≠ 0 := by
  let A := {u : X | ⟪u,v⟫ ≠ 0}
  have op : IsOpen A := isOpen_ne_fun (continuous_id.inner continuous_const) continuous_const
  apply residual_of_dense_open op
  intro u
  by_cases hu : ⟪u,v⟫ = 0
  · let f (t : ℝ) := u+t • v
    have cf : Continuous f := by unfold f; fun_prop
    have sub : ({0}ᶜ : Set ℝ) ⊆ f ⁻¹' closure A := by
      intro t ht
      apply subset_closure
      change ⟪u+t • v,v⟫ ≠ 0
      rw [inner_add_left,hu,zero_add,real_inner_smul_left]
      exact mul_ne_zero ht (real_inner_self_pos.mpr nv).ne'
    have h := closure_minimal sub (isClosed_closure.preimage cf) ((dense_compl_singleton (0:ℝ)) 0)
    simpa only [mem_preimage,f,zero_smul,add_zero] using h
  exact subset_closure hu

private def Separate (p q w u : X) :=
  ⟪u,p-q⟫ ≠ 0 ∧ ∀ i j : ℤ, ⟪u,((i:ℝ)/(j:ℝ)) • (p-q) - (p-w)⟫ ≠ 0

private theorem no_ratio (hp : StrictPeak S p) (hq : StrictPeak S q) (hw : StrictPeak S w)
    (pq : p ≠ q) (pw : p ≠ w) (qw : q ≠ w) : ∀ᶠ u in residual X, Separate p q w u := by
  have all : ∀ᶠ u in residual X, ∀ i j : ℤ, ⟪u,((i:ℝ)/(j:ℝ)) • (p-q) - (p-w)⟫ ≠ 0 :=
    eventually_countable_forall.mpr fun _ => eventually_countable_forall.mpr fun _ =>
      avoid (not_aligned hp hq hw pq pw qw _)
  exact (avoid (sub_ne_zero.mpr pq)).and all

private theorem Separate.smul {u : X} (sep : Separate p q w u) {c : ℝ} (hc : c ≠ 0) :
    Separate p q w (c • u) := by
  refine ⟨?_,fun i j => ?_⟩
  · rw [real_inner_smul_left]
    exact mul_ne_zero hc sep.1
  rw [real_inner_smul_left]
  exact mul_ne_zero hc (sep.2 i j)

private theorem Separate.exclude {u : X} (sep : Separate p q w u) {r : ℝ}
    (pr : 0 < r) {i j k : ℤ}
    (ep : (i:ℝ)*(2*Real.pi) = r*(1-⟪u,p⟫))
    (eq : (j:ℝ)*(2*Real.pi) = r*(1-⟪u,q⟫))
    (ew : (k:ℝ)*(2*Real.pi) = r*(1-⟪u,w⟫)) : False := by
  have a : r * ⟪u,p-q⟫ = ((j-i:ℤ):ℝ)*(2*Real.pi) := by
    rw [inner_sub_right,Int.cast_sub]
    linear_combination ep - eq
  have b : r * ⟪u,p-w⟫ = ((k-i:ℤ):ℝ)*(2*Real.pi) := by
    rw [inner_sub_right,Int.cast_sub]
    linear_combination ep - ew
  have ne : ((j-i:ℤ):ℝ) ≠ 0 := by
    intro h
    rw [h,zero_mul] at a
    exact mul_ne_zero pr.ne' sep.1 a
  apply sep.2 (k-i) (j-i)
  rw [inner_sub_right,real_inner_smul_right]
  apply mul_left_cancel₀ pr.ne'
  rw [mul_zero,mul_sub,mul_left_comm r _ _,a,b,← mul_assoc,div_mul_cancel₀ _ ne,sub_self]

def gridHit (r x : ℝ) := Real.cos (r*(1-x)) = 1 ∨ Real.cos (r*(1+x)) = 1

private theorem signed_hit {u : X} {r : ℝ} (hit : gridHit r ⟪u,p⟫) :
    ∃ (s : Bool) (i : ℤ), (i:ℝ)*(2*Real.pi) = r*(1-⟪u,side p s⟫) := by
  rcases hit with h|h
  · exact ⟨true,(Real.cos_eq_one_iff _).mp h⟩
  refine ⟨false,?_⟩
  change ∃ i : ℤ, (i:ℝ)*(2*Real.pi) = r*(1-⟪u,-p⟫)
  rw [inner_neg_right,sub_neg_eq_add]
  exact (Real.cos_eq_one_iff _).mp h

theorem generic_axis (body : Body S) (sym : -S = S) (bad : ¬ FourHull S) :
    ∃ u : X, supportValue S 0 u = 1 ∧ ∀ r : ℝ, 0 < r →
      ∃ p, StrictPeak S p ∧ ¬ gridHit r ⟪u,p⟫ := by
  obtain ⟨x,hx⟩ := body.full.mono interior_subset
  obtain ⟨p,hp,_⟩ := peak_outside body sym bad hx hx
  obtain ⟨q,hq,out⟩ := peak_outside body sym bad hp.1 hp.1
  obtain ⟨w,hw,miss⟩ := peak_outside body sym bad hp.1 hq.1
  have qp : q ≠ p := fun e => out (by simp [e])
  have qn : q ≠ -p := fun e => out (by simp [e])
  have wp : w ≠ p := fun e => miss (by simp [e])
  have wn : w ≠ -p := fun e => miss (by simp [e])
  have wq : w ≠ q := fun e => miss (by simp [e])
  have wm : w ≠ -q := fun e => miss (by simp [e])
  have good : ∀ᶠ v in residual X, ∀ s t l : Bool,
      Separate (side p s) (side q t) (side w l) v :=
    eventually_countable_forall.mpr fun s => eventually_countable_forall.mpr fun t =>
      eventually_countable_forall.mpr fun l =>
        no_ratio (side_peak sym hp s) (side_peak sym hq t) (side_peak sym hw l)
          (side_ne qp qn s t) (side_ne wp wn s l) (side_ne wq wm t l)
  have off : ({0}ᶜ : Set X) ∈ residual X :=
    residual_of_dense_open isOpen_compl_singleton (dense_compl_singleton _)
  obtain ⟨v,hv,nv⟩ := (dense_of_mem_residual (inter_mem good off)).nonempty
  obtain ⟨h,val,pos,_⟩ := support_norm body sym
  have pv := pos v nv
  let u := (h v)⁻¹ • v
  refine ⟨u,?_,?_⟩
  · unfold u
    rw [← val,map_smul_eq_mul,Real.norm_of_nonneg (inv_nonneg.mpr pv.le),inv_mul_cancel₀ pv.ne']
  intro r pr
  by_contra! hit
  obtain ⟨s,i,ep⟩ := signed_hit (hit p hp)
  obtain ⟨t,j,eq⟩ := signed_hit (hit q hq)
  obtain ⟨l,k,ew⟩ := signed_hit (hit w hw)
  exact ((hv s t l).smul (inv_ne_zero pv.ne')).exclude pr ep eq ew

end Matheron.Profile
