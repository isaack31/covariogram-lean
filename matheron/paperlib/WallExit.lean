import MeanLaw
import PlaneDepth
import DepthTrace

open Set Metric MeasureTheory Filter ConvexBody
open scoped Pointwise RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Wall
open Surface Caps
variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A horizontal covector annihilates the kernel of the projection. -/
def horizontal (p : V →ₗ[ℝ] X) : Set V := {u | ∀ w, p w = 0 → ⟪w,u⟫ = 0}

theorem closed_horizontal (p : V →ₗ[ℝ] X) : IsClosed (horizontal p) := by
  rw [show horizontal p = ⋂ w, ⋂ _ : p w = 0, {u | ⟪w,u⟫ = 0} by ext; simp [horizontal]]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_const.inner continuous_id) continuous_const

/-- Some displacement of the scaled test takes the point outside D. -/
def exits (D C : Set X) (t : ℝ) := {x : X | ∃ v ∈ C, x + t • v ∉ D}

theorem open_exits {D : Set X} (k : IsClosed D) (C : Set X) (t : ℝ) :
    IsOpen (exits D C t) := by
  rw [show exits D C t = ⋃ v ∈ C, (fun x => x+t • v) ⁻¹' Dᶜ by ext; simp [exits]]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    k.isOpen_compl.preimage (continuous_id.add continuous_const)

/-- At a regular boundary point, strict inward displacement works
uniformly on a compact family of directions. -/
private theorem inward (h : Body K) {x u : V} (hx : x ∈ K) (hu : ‖u‖ = 1)
    (uniq : ∀ v, ‖v‖ = 1 → depth h v x = 0 → v = u)
    (C : ConvexBody V) (b : V) (neg : C.innerSupportFun u < ⟪u,b⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ w ∈ C, x + t • (w-b) ∈ K := by
  let f (v : V) := C.innerSupportFun v - ⟪v,b⟫
  let A := sphere (0 : V) 1 ∩ {v | 0 ≤ f v}
  have cf : Continuous f := (Mean.support_continuous C).sub (continuous_id.inner continuous_const)
  have k : IsCompact A := (isCompact_sphere _ _).inter_right (isClosed_le continuous_const cf)
  have ne : A.Nonempty := by
    obtain ⟨y,hy⟩ := C.nonempty
    refine ⟨-u,mem_sphere_zero_iff_norm.mpr ((norm_neg u).trans hu),?_⟩
    change 0 ≤ C.innerSupportFun (-u) - ⟪-u,b⟫
    apply sub_nonneg.mpr
    refine le_trans ?_ (inner_le_innerSupportFun _ hy)
    rw [inner_neg_left,inner_neg_right,neg_le_neg_iff]
    exact (inner_le_innerSupportFun _ hy).trans neg.le
  have cd : Continuous (fun v => depth h v x) :=
    (h.support 0).continuous.sub (continuous_id.inner continuous_const)
  obtain ⟨v,hv,m⟩ := k.exists_isMinOn ne cd.continuousOn
  have l : 0 < depth h v x := by
    refine lt_of_le_of_ne (depth_nonneg h v hx) ?_
    intro z
    have e := uniq v (mem_sphere_zero_iff_norm.mp hv.1) z.symm
    exact (not_le_of_gt neg) (e ▸ sub_nonneg.mp hv.2)
  obtain ⟨R,r⟩ := k.exists_bound_of_continuousOn cf.continuousOn
  have o : Tendsto (fun t : ℝ => t*R) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto (fun t : ℝ => t*R) (𝓝 0) (𝓝 (0*R)) from
        (continuous_id.mul continuous_const).tendsto 0) (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin,o.eventually (gt_mem_nhds l)] with t ht he
  intro w hw
  refine Windows.mem_of_unit h (fun a ha => ?_)
  have eq : depth h a (x + t • (w-b)) = depth h a x - t * ⟪a,w-b⟫ := by
    rw [depth,depth,inner_add_right,real_inner_smul_right];ring
  rw [eq,sub_nonneg]
  change 0 < t at ht
  have le : ⟪a,w-b⟫ ≤ f a := by
    rw [inner_sub_right,real_inner_comm w a]
    exact sub_le_sub (inner_le_innerSupportFun _ hw) le_rfl
  refine (mul_le_mul_of_nonneg_left le ht.le).trans ?_
  by_cases z : 0 ≤ f a
  · have mem : a ∈ A := ⟨mem_sphere_zero_iff_norm.mpr ha,z⟩
    have bd : f a ≤ R := (le_abs_self _).trans (r a mem)
    exact (mul_le_mul_of_nonneg_left bd ht.le).trans (he.le.trans (m mem))
  · exact (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_ge z)).trans (depth_nonneg h a hx)

private theorem adjust (p : V →ₗ[ℝ] X) {u : V} (off : u ∉ horizontal p) (a : ℝ) :
    ∃ w, p w = 0 ∧ ⟪u,w⟫ = a := by
  unfold horizontal at off
  simp only [mem_ofPred_eq,not_forall] at off
  obtain ⟨v,hv,n⟩ := off
  refine ⟨(a / ⟪v,u⟫) • v,by rw [map_smul,hv,smul_zero],?_⟩
  rw [real_inner_smul_right,real_inner_comm v u,div_mul_cancel₀ _ n]

open scoped Classical in
def cutoff (p : V →ₗ[ℝ] X) (C : ConvexBody V) : V → ℝ :=
  (horizontal p).indicator C.innerSupportFun

theorem limit_exit (h : Body K) (p : V →ₗ[ℝ] X) (C : ConvexBody V)
    {x u r : V} (hx : x ∈ K) (hu : ‖u‖ = 1) (hr : ⟪u,r⟫ = 1)
    (support : ∀ y ∈ K, ⟪u,y⟫ ≤ ⟪u,x⟫)
    (uniq : ∀ v, ‖v‖ = 1 → depth h v x = 0 → v = u)
    {s : ℝ} (hs : 0 < s) (ne : s ≠ cutoff p C u) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      p (x - t • (s • r)) ∈ exits (p '' K) (p '' (C : Set V)) t ↔ s < cutoff p C u := by
  have stay (b : V) (pb : p b = p (s • r)) (hb : C.innerSupportFun u < ⟪u,b⟫) :
      ∀ᶠ t : ℝ in 𝓝[>] 0,
        p (x - t • (s • r)) ∉ exits (p '' K) (p '' (C : Set V)) t := by
    filter_upwards [inward h hx hu uniq C b hb] with t ht
    rintro ⟨_,⟨w,hw,rfl⟩,out⟩
    apply out
    refine ⟨_,ht w hw,?_⟩
    rw [map_add,map_smul,map_sub,pb,map_sub,smul_sub]
    simp only [map_smul]
    abel
  by_cases wall : u ∈ horizontal p
  · rw [cutoff,indicator_of_mem wall] at ne ⊢
    rcases lt_or_gt_of_ne ne with a|a
    · obtain ⟨w,hw,eq⟩ := C.exists_mem_inner_eq_innerSupportFun u
      filter_upwards [self_mem_nhdsWithin] with t ht
      refine iff_of_true ⟨p w,mem_image_of_mem _ hw,?_⟩ a
      rintro ⟨y,hy,e⟩
      have z := wall (y-(x-t • (s • r)+t • w)) (by rw [map_sub,map_add,map_smul,e,sub_self])
      rw [real_inner_comm,inner_sub_right,inner_add_right,inner_sub_right,
        real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,hr,
        real_inner_comm w u,eq] at z
      change 0 < t at ht
      nlinarith [support y hy]
    · have b : C.innerSupportFun u < ⟪u,s • r⟫ := by rwa [real_inner_smul_right,hr,mul_one]
      filter_upwards [stay _ rfl b] with t ht
      exact iff_of_false ht (not_lt.mpr a.le)
  · rw [cutoff,indicator_of_notMem wall]
    obtain ⟨v,hv,e⟩ := adjust p wall (C.innerSupportFun u + 1 - s)
    have b : C.innerSupportFun u < ⟪u,s • r+v⟫ := by
      rw [inner_add_right,real_inner_smul_right,hr,e]; linarith
    filter_upwards [stay (s • r+v) (by rw [map_add,hv,add_zero]) b] with t ht
    exact iff_of_false ht (not_lt.mpr hs.le)

end Matheron.Wall
