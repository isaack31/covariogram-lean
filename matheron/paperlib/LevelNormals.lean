import ContactFrame
import Mathlib.Topology.Baire.Lemmas

/-! Along a real slope chart, contact with any compact subset of a
projection persists locally outside a meagre set of slopes. Both signs
of the normal are handled on the same residual set. -/
open Set Filter Metric Matheron.Liu
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {D L : Set X} {x : X}

def supportsAt (D : Set X) (x u : X) := ∀ y ∈ D, ⟪u,y⟫ ≤ ⟪u,x⟫

def hitsLevel (D L : Set X) (u : X) := ∃ x ∈ L, supportsAt D x u

theorem level_closed (D : Set X) (k : IsCompact L) : IsClosed {u | hitsLevel D L u} := by
  let : CompactSpace L := isCompact_iff_compactSpace.mp k
  let U := {p : X × L | ∀ y ∈ D, ⟪p.1,y⟫ ≤ ⟪p.1,(p.2:X)⟫}
  have cl : IsClosed U := by
    unfold U
    simp only [ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le (continuous_fst.inner continuous_const)
        (continuous_fst.inner (continuous_subtype_val.comp continuous_snd))
  have eq : {u | hitsLevel D L u} = Prod.fst '' U := by
    ext u
    constructor
    · rintro ⟨y,hy,h⟩
      exact ⟨(u,⟨y,hy⟩),h,rfl⟩
    · rintro ⟨⟨v,y⟩,h,rfl⟩
      exact ⟨y,y.property,h⟩
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ cl

private theorem generic_interior {S : Set ℝ} (cl : IsClosed S) :
    ∀ᶠ r in residual ℝ, r ∈ S → ∀ᶠ t in 𝓝 r, t ∈ S := by
  have den : Dense (frontier S)ᶜ := by
    rw [dense_iff_closure_eq,closure_compl,interior_frontier cl,compl_empty]
  filter_upwards [residual_of_dense_Gδ isClosed_frontier.isOpen_compl.isGδ den] with r hr h
  exact mem_interior_iff_mem_nhds.mp (by
    by_contra no
    exact hr ⟨subset_closure h,no⟩)

private def slope (b t : ℝ) : X := b • (unit2 0 + t • unit2 1)

private theorem local_slope {b r : ℝ} (hb : b ≠ 0)
    (near : ∀ᶠ t in 𝓝 r, hitsLevel D L (slope b t)) :
    ∀ᶠ u in 𝓝 (slope b r), hitsLevel D L u := by
  have left : slope b r 0 = b := by simp [slope,unit2]
  have right : slope b r 1 = b*r := by simp [slope,unit2]
  have nz : slope b r 0 ≠ 0 := by rwa [left]
  have h : ContinuousAt (fun u : X => u 1 / u 0) (slope b r) := by fun_prop (disch := assumption)
  have lim : Tendsto (fun u : X => u 1 / u 0) (𝓝 (slope b r)) (𝓝 r) := by
    simpa only [right,left,mul_div_cancel_left₀ _ hb] using h.tendsto
  have pos : ∀ᶠ u in 𝓝 (slope b r), 0 < u 0 / b := by
    have c : Continuous (fun u : X => u 0 / b) := by fun_prop
    exact (c.tendsto _).eventually (lt_mem_nhds (by rw [left,div_self hb]; exact zero_lt_one))
  filter_upwards [lim.eventually near,pos] with u hu pu
  have ne : u 0 ≠ 0 := by intro e; simp [e] at pu
  have eq : u = (u 0/b) • slope b (u 1/u 0) := by
    ext j
    fin_cases j <;> simp [slope,unit2] <;> field_simp
  obtain ⟨z,hz,maxi⟩ := hu
  refine ⟨z,hz,fun y hy => ?_⟩
  rw [eq,real_inner_smul_left,real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (maxi y hy) pu.le

theorem generic_level (D : Set X) (k : IsCompact L) :
    ∀ᶠ r in residual ℝ, ∀ b : ℝ, b ≠ 0 →
      hitsLevel D L (b • (unit2 0 + r • unit2 1)) →
      ∀ᶠ u in 𝓝 (b • (unit2 0 + r • unit2 1)), hitsLevel D L u := by
  have signs (b : ℝ) := generic_interior ((level_closed D k).preimage
    (show Continuous (slope b) by unfold slope; fun_prop))
  filter_upwards [signs 1,signs (-1)] with r p m b hb
  have scale (c : ℝ) (pc : 0 < c) (t : ℝ) :
      hitsLevel D L (slope (c*b) t) ↔ hitsLevel D L (slope b t) := by
    simp only [hitsLevel,supportsAt,slope,mul_smul,real_inner_smul_left,mul_le_mul_iff_right₀ pc]
  have sign (d : ℝ) (pd : 0 < d/b)
      (good : hitsLevel D L (slope d r) → ∀ᶠ t in 𝓝 r, hitsLevel D L (slope d t))
      (hr : hitsLevel D L (slope b r)) : ∀ᶠ u in 𝓝 (slope b r), hitsLevel D L u := by
    have iff (t) := scale _ pd t
    simp only [div_mul_cancel₀ _ hb] at iff
    exact local_slope hb ((good ((iff r).mpr hr)).mono fun t ht => (iff t).mp ht)
  rcases hb.lt_or_gt with neg|pos
  · exact sign (-1) (div_pos_of_neg_of_neg (by norm_num) neg) m
  · exact sign 1 (one_div_pos.mpr pos) p

/-- All supporting normals of the smaller set at x must satisfy the
local support comparison. Separation then gives a whole neighbourhood. -/
theorem local_level (k : IsCompact L) (v : Convex ℝ L) (hx : x ∈ L)
    (hit : ∀ u ∈ sphere (0:X) 1, supportsAt L x u → ∀ᶠ w in 𝓝 u, hitsLevel D L w) :
    ∀ᶠ y in 𝓝 x, y ∈ D → y ∈ L := by
  let R (p : X × X) := p.1 ∈ D → ∃ z ∈ L, ⟪p.2,p.1⟫ ≤ ⟪p.2,z⟫
  have near (u) (hu : u ∈ sphere (0:X) 1) : ∀ᶠ p in 𝓝 (x,u), R p := by
    by_cases sup : supportsAt L x u
    · filter_upwards [(continuous_snd.tendsto (x,u)).eventually (hit u hu sup)] with p hp hy
      obtain ⟨z,hz,h⟩ := hp
      exact ⟨z,hz,h _ hy⟩
    unfold supportsAt at sup
    push Not at sup
    obtain ⟨z,hz,h⟩ := sup
    have op : IsOpen {p : X × X | ⟪p.2,p.1⟫ < ⟪p.2,z⟫} :=
      isOpen_lt (continuous_snd.inner continuous_fst) (continuous_snd.inner continuous_const)
    filter_upwards [op.mem_nhds (show (x,u) ∈ _ from h)] with p hp _
    exact ⟨z,hz,le_of_lt hp⟩
  filter_upwards [tube_eventually (p := R) (isCompact_sphere _ _) near] with y hy hd
  by_contra no
  obtain ⟨f,t,lt,gt⟩ := geometric_hahn_banach_closed_point v k.isClosed no
  let a := (InnerProductSpace.toDual ℝ X).symm f
  have sep (z) (hz : z ∈ L) : ⟪a,z⟫ < ⟪a,y⟫ := by
    simpa only [a,InnerProductSpace.toDual_symm_apply] using (lt z hz).trans gt
  have na : a ≠ 0 := by intro e; have := sep x hx; simp [e] at this
  have pa := norm_pos_iff.mpr na
  obtain ⟨z,hz,ge⟩ := hy (‖a‖⁻¹ • a) (by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ pa.ne']) hd
  change ⟪‖a‖⁻¹ • a,y⟫ ≤ ⟪‖a‖⁻¹ • a,z⟫ at ge
  rw [real_inner_smul_left,real_inner_smul_left] at ge
  exact (mul_lt_mul_of_pos_left (sep z hz) (inv_pos.mpr pa)).not_ge ge

end Matheron.Boundary
