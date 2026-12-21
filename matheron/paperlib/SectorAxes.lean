import PairedShift

/-! Lift the physical slope coordinate to a basis of the horizontal
dual. The coefficient of the selected unit normal stays in [1, 8/7]. -/
open Set MeasureTheory Filter Metric Matheron.Surface Matheron.Boundary Matheron.Liu
open scoped ENNReal Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Axes" => OrthonormalBasis (Fin 2) ℝ X
local notation "Frame" => (E ≃L[ℝ] (X × Y))
variable {K L P Q : Set E} {D : Set X} {hD : Body D} {n : X} {e : Frame} {b : C(E,ℝ)}


theorem sector_axes (ker : ∀ x, (e x).1 = 0 ↔ x ∈ directions (summand b)) (B : Axes) :
    ∃ l r : E, l ∈ (directions (summand b))ᗮ ∧ r ∈ (directions (summand b))ᗮ ∧
      (∀ i ∈ horizontal b, ∃ s t : ℂ, i = s • Liu.axis l + t • Liu.axis r) ∧
      ∀ n : X, 7/8 ≤ ⟪B 0,n⟫ →
        ∃ α : ℝ, 0 < α ∧ α ≤ 8/7 ∧ Liu.axis (l + tilt B n • r) = (α:ℂ) • baseAxis e n := by
  have pick (w : X) : ∃ v ∈ (directions (summand b))ᗮ, ∀ x, ⟪v,x⟫ = ⟪w,(e x).1⟫ := by
    obtain ⟨v,hv⟩ := baseAxis_real e w
    have eq (x : E) : ⟪v,x⟫ = ⟪w,(e x).1⟫ :=
      Complex.ofReal_injective (DFunLike.congr_fun hv.symm x)
    refine ⟨v,((directions (summand b)).mem_orthogonal' _).mpr ?_,eq⟩
    intro x hx
    rw [eq,(ker x).mpr hx,inner_zero_right]
  obtain ⟨l,hl,f⟩ := pick (B 0)
  obtain ⟨r,hr,g⟩ := pick (B 1)
  refine ⟨l,r,hl,hr,?_,?_⟩
  · intro i hi
    let d (j : Fin 2) := e.symm (B j,0)
    refine ⟨i (d 0),i (d 1),?_⟩
    ext1 x
    let y := (e x).1
    have split := B.sum_repr' y
    rw [Fin.sum_univ_two] at split
    have mem : x - (⟪B 0,y⟫ • d 0 + ⟪B 1,y⟫ • d 1) ∈ directions (summand b) := by
      apply (ker _).mp
      rw [map_sub,map_add,map_smul,map_smul]
      simp only [d,e.apply_symm_apply]
      exact sub_eq_zero.mpr split.symm
    have z := hi _ mem
    rw [map_sub,sub_eq_zero,map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul] at z
    change i x = i (d 0) * (⟪l,x⟫:ℂ) + i (d 1) * (⟪r,x⟫:ℂ)
    rw [z,f,g]
    unfold y
    ring
  intro n hn
  have p : 0 < ⟪B 0,n⟫ := by linarith
  refine ⟨⟪B 0,n⟫⁻¹,inv_pos.mpr p,?_,?_⟩
  · rw [inv_eq_one_div,div_le_iff₀ p]
    linarith
  have z : B 0 + tilt B n • B 1 = ⟪B 0,n⟫⁻¹ • n := by
    exact (eq_inv_smul_iff₀ p.ne').mpr (tilt_axis B n p)
  ext1 x
  change (⟪l + tilt B n • r,x⟫:ℂ) = (↑(⟪B 0,n⟫⁻¹):ℂ) * (⟪n,(e x).1⟫:ℂ)
  rw [inner_add_left,real_inner_smul_left,f,g,← real_inner_smul_left,
    ← inner_add_left,z,real_inner_smul_left,Complex.ofReal_mul]

theorem front_chart (hD : Body D) (poles : GoodPoles D n) {δ M : ℝ} (A : SideChart D n δ M) :
    RegularPole D A.chart.p n := by
  obtain ⟨⟨p,hp,atp,ok⟩,_⟩ := poles
  have top := (sub_eq_zero.mp ((A.depth A.chart.p).symm.trans (by simp [ArcChart.depth]))).symm
  have eq : ⟪n,A.chart.p⟫ = ⟪n,p⟫ := by
    apply le_antisymm (atp _ A.pole)
    rw [top]
    simpa only [sub_zero] using hD.le_support 0 n hp
  rwa [ok.1 _ A.pole eq]

end Matheron.Contact.Facet
