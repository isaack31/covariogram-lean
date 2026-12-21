import SectorAxes

/-! Vanishing rear ratio on a set of positive surface measure needs
neither a doubling bound at one fixed normal nor a vertical sweep. -/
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


def VanishingRatio (D : Set X) (n : X) : Prop :=
  ∃ p ∈ D, ∃ q ∈ D, supportsAt D p n ∧ supportsAt D q (-n) ∧ SupportRatio D p q n 0

private theorem pole_mem (hD : Body D) {δ M : ℝ} (A : SideChart D n δ M) (hn : ‖n‖ = 1) :
    A.chart.p ∈ normalPatch D {n} := by
  refine ⟨A.pole,n,rfl,hn,fun w hw => ?_⟩
  have top := (sub_eq_zero.mp ((A.depth A.chart.p).symm.trans (by simp [ArcChart.depth]))).symm
  rw [top]
  simpa only [sub_zero] using hD.le_support 0 n hw

theorem vanishing_test (ker : ∀ x, (e x).1 = 0 ↔ x ∈ directions (summand b))
    (B : Axes) (P : AngularPatch (surface (body hD))) (coord : P.x = tilt B)
    (unit : P.F ⊆ sphere (0:X) 1)
    (regular : ∀ x ∈ P.F, 7/8 ≤ ⟪B 0,x⟫ ∧ GoodPoles D x)
    {S : Set X} (sub : S ⊆ P.start) (mass : surface (body hD) S ≠ 0)
    (front : ∀ n ∈ S, RealContact K e D hD n ∧ RealContact L e D hD n ∧ VanishingRatio D n) :
    ScaledAt K L b (fun _ => 0) := by
  obtain ⟨l,r,hl,hr,span,axis⟩ := sector_axes ker B
  obtain ⟨δ,M,pd,charts⟩ := opposite_charts hD
  let c : ℝ := 1/1026
  have pc : 0 < c := by unfold c; norm_num
  let A := max 131072 (Real.exp 1)
  have pa : 0 < A := lt_of_lt_of_le (by norm_num : (0:ℝ) < 131072) (le_max_left _ _)
  let d := (1/8)*min (1/(512*A)) (c/Real.exp 1)
  have pos : 0 < d := by unfold d; positivity
  obtain ⟨R,hr'⟩ := exists_gt (max 2 (4*(1+513*c*Real.exp 1)/d))
  have gap := (div_lt_iff₀ pos).mp ((le_max_right _ _).trans_lt hr')
  refine ⟨l,r,hl,hr,span,D,hD,P,A,R,S,le_rfl,((le_max_left _ _).trans_lt hr').le,sub,mass,?_⟩
  intro y hy
  have fy := P.sub (sub hy)
  have one := mem_sphere_zero_iff_norm.mp (unit fy)
  obtain ⟨bd,poles⟩ := regular y fy
  obtain ⟨α,pα,small,ax⟩ := axis y bd
  obtain ⟨U,W,shear,flip,_⟩ := charts y one
  have reg := front_chart hD poles U
  obtain ⟨ck,cl,p,hp,q,hq,sp,sq,cmp⟩ := front y hy
  have ep : p = U.chart.p := reg.1 _ hp
    (le_antisymm (by
      have top := (sub_eq_zero.mp ((U.depth U.chart.p).symm.trans (by simp [ArcChart.depth]))).symm
      rw [top]
      simpa only [sub_zero] using hD.le_support 0 y hp) (sp _ U.pole))
  have eq : q = W.chart.p := poles.2 ⟨hq,-y,rfl,by rwa [norm_neg],sq⟩
    (pole_mem hD W (by rwa [norm_neg]))
  rw [ep,eq] at cmp
  refine ⟨one,δ,M,0,c,U,W,pd,shear,flip,reg,fun h => (lt_irrefl _ h).elim,
    ⟨le_rfl,zero_lt_one⟩,cmp,pc,gap,?_⟩
  intro s t w τ z ht hw band sector
  rw [ite_eq_left rfl]
  right
  right
  apply realPole_of_axis ck cl pα pc (by unfold c; linarith)
    (by rw [coord]; exact ax) tendsto_const_nhds ht hw
  filter_upwards [sector] with j hj
  rwa [(band j).2.2.2]

end Matheron.Contact.Facet
