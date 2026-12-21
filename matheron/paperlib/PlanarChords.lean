import CapDiameters

/-! Uniformity over all unit normals follows from a single interior ball.
The level set uses the intrinsic support value and does not depend on
the point or orthonormal frame chosen in the proof. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

open Matheron.Surface InnerProductGeometry

def chordDiameter (K : Set E) (n : E) (h : ℝ) : ℝ :=
  diam {y ∈ K | supportValue K 0 n - ⟪n,y⟫ = h}

variable {K : Set E} {c n : E} {ρ R r h : ℝ}

theorem centered_chart (hK : Body K) (hn : ‖n‖ = 1) (pρ : 0 < ρ)
    (ins : closedBall c ρ ⊆ K) (out : K ⊆ closedBall c R) :
    ∃ A : ArcChart, A.e 1 = n ∧ A.p ∈ K ∧ A.abscissa c = 0 ∧
      ρ ≤ A.depth c ∧ |A.q| * ρ ≤ R ∧
      ∀ y, A.depth y = supportValue K 0 n - ⟪n,y⟫ := by
  obtain ⟨e,he⟩ := frame_of_normal n hn
  obtain ⟨p,hp,eq,sup⟩ := hK.max_support 0 n
  simp only [sub_zero] at eq sup
  let H := ⟪n,p-c⟫
  have large : ρ ≤ H := by
    have mem : c + ρ • n ∈ K := ins (by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
        Real.norm_of_nonneg pρ.le,hn,mul_one])
    have b := sup _ mem
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn] at b
    unfold H
    rw [inner_sub_right]
    linarith
  have ph := pρ.trans_le large
  let q := -⟪e 0,c-p⟫/H
  let A : ArcChart := ⟨e,p,q⟩
  have depth (y : E) : A.depth y = ⟪n,p-y⟫ := by
    change ⟪e 1,p-y⟫ = _
    rw [he]
  refine ⟨A,he,hp,?_,by rw [depth]; exact large,?_,fun y => ?_⟩
  · rw [ArcChart.abscissa,depth]
    change ⟪e 0,c-p⟫ + (-⟪e 0,c-p⟫/H)*H = 0
    rw [div_mul_cancel₀ _ ph.ne',add_neg_cancel]
  · have b : ‖c-p‖ ≤ R := by rw [← dist_eq_norm,dist_comm]; exact out hp
    have le : |⟪e 0,c-p⟫| ≤ R := (abs_real_inner_le_norm _ _).trans (by
      rw [e.norm_eq_one,one_mul]; exact b)
    change |q| * ρ ≤ R
    apply (mul_le_mul_of_nonneg_left large (abs_nonneg q)).trans
    rwa [show |q| = |⟪e 0,c-p⟫| / H by unfold q; rw [abs_div,abs_neg,abs_of_pos ph],
      div_mul_cancel₀ _ ph.ne']
  · rw [depth,inner_sub_right,eq]

theorem chord_cap (hK : Body K) (hn : ‖n‖ = 1) (pρ : 0 < ρ)
    (ins : closedBall c ρ ⊆ K) (out : K ⊆ closedBall c R)
    (ph : 0 < h) (deep : 2*h ≤ ρ) (pr : 0 < r) (small : r ≤ 1/4)
    (thin : 8*R*r ≤ ρ) {U : Set E} (cap : CapWindow n r U) :
    (1/8)*min ((surface (body hK)).real U) (h/r) ≤ chordDiameter K n h ∧
      chordDiameter K n h ≤ 4*((surface (body hK)).real U + h/r) := by
  obtain ⟨A,he,hp,mid,large,sh,depth⟩ := centered_chart hK hn pρ ins out
  have eq : chordDiameter K n h = diam (A.chord K h) := by
    simp only [chordDiameter,ArcChart.chord,depth]
  have shear : 8 * |A.q| * r ≤ 1 := by
    apply le_of_mul_le_mul_right _ pρ
    linarith only [mul_le_mul_of_nonneg_right sh pr.le,thin]
  have above (y : E) (hy : y ∈ K) : 0 ≤ A.depth y := by
    rw [depth,sub_nonneg]
    simpa using hK.le_support 0 n hy
  rw [eq]
  exact A.chord_estimate hK hp (ins (mem_closedBall_self pρ.le)) mid above
    ph (deep.trans large) pr small shear (he.symm ▸ cap)

/-- A single threshold works simultaneously for the angular and chordal metrics. -/
theorem uniform_chords (hK : Body K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ ∀ n : E, ‖n‖ = 1 → ∀ h r : ℝ,
      0 < h → h ≤ δ → 0 < r → r ≤ δ → ∀ U : Set E, CapWindow n r U →
      (1/8)*min ((surface (body hK)).real U) (h/r) ≤ chordDiameter K n h ∧
      chordDiameter K n h ≤ 4*((surface (body hK)).real U + h/r) := by
  obtain ⟨c,hc⟩ := hK.full
  obtain ⟨ρ,pρ,ins⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨R,out⟩ := hK.compact.isBounded.subset_closedBall c
  have pR : 0 ≤ R := by simpa using mem_closedBall.mp (out (interior_subset hc))
  let δ := min (1/4) (min (ρ/2) (ρ/(8*(R+1))))
  have sm : δ ≤ 1/4 := min_le_left _ _
  refine ⟨δ,by unfold δ; positivity,sm,fun n hn h r ph dh pr dr U cap => ?_⟩
  obtain ⟨a,b⟩ := le_min_iff.mp (show δ ≤ min (ρ/2) (ρ/(8*(R+1))) from min_le_right _ _)
  have size := (le_div_iff₀ (by positivity)).mp (dr.trans b)
  exact chord_cap hK hn pρ ins out ph (by linarith) pr (dr.trans sm) (by linarith) cap

end Matheron.Contact
