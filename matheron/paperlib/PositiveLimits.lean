import ComplexWindows

/-! The positive-ratio case of the physical direction test. The set of
contacts is chosen with a single fixed origin in the second summand. -/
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
variable {K L P Q : Set E} {D : Set X} {hd : Body D} {n : X} {e : Frame} {b : C(E,ℝ)}

private theorem chart_peak (hd : Body D) {δ M : ℝ} (A : SideChart D n δ M) :
    supportsAt D A.chart.p n := by
  intro y hy
  have top := (sub_eq_zero.mp ((A.depth A.chart.p).symm.trans (by simp [ArcChart.depth]))).symm
  rw [top]
  simpa only [sub_zero] using hd.le_support 0 n hy

private theorem scale_axis {i r : V} {α c : ℝ} (pc : 0 < c) (pα : 0 < α)
    (bound : 513*c*α ≤ 1) (axis : i = (α:ℂ) • baseAxis e n)
    {w : ℕ → ℂ} (large : Tendsto (fun j => (w j).im) atTop atTop)
    (sector : ∀ᶠ j in atTop, ‖w j‖ ≤ 513*(w j).im)
    (τ : ℕ → ℂ) :
    ∀ᶠ j in atTop,
      (0:V) + τ j • r + w j • i =
        ((0:V) + τ j • r) + (w j * α) • baseAxis e n ∧
      0 < (w j * α).im ∧ (w j * α).im * (c/(w j).im) = c*α ∧
      c/(w j).im * ‖w j * α‖ ≤ 1 := by
  filter_upwards [large.eventually (eventually_gt_atTop (0:ℝ)),sector] with j pj hj
  refine ⟨?_,?_,?_,?_⟩
  · rw [axis]
    congr 1
    ext1 x
    exact (mul_assoc _ _ _).symm
  · simpa only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
      using mul_pos pj pα
  · rw [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
    field_simp
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg pα.le]
  exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj pα.le)
    (div_pos pc pj).le).trans_eq (show c / (w j).im * (513 * (w j).im * α) = 513*c*α by
      field_simp)).trans bound

theorem positive_test (ker : ∀ x, (e x).1 = 0 ↔ x ∈ directions (summand b))
    {B : Axes} {G : AngularPatch (surface (body hd))} {θ : ℝ≥0∞}
    (deficit : DeficitOn hd B G θ) {S : Set X} (sub : S ⊆ G.start)
    (mass : surface (body hd) S ≠ 0)
    (test : ∀ n ∈ S, PositiveContact K L e hd n) :
    ScaledAt K L b (fun _ => 0) := by
  obtain ⟨l,r,hl,hr,span,axis⟩ := sector_axes ker B
  obtain ⟨δ,M,pd,charts⟩ := opposite_charts hd
  let c : ℝ := 1/1026
  have pc : 0 < c := by unfold c; norm_num
  let A := max 131072 (Real.exp 1)
  have pa : 0 < A := lt_of_lt_of_le (by norm_num : (0:ℝ) < 131072) (le_max_left _ _)
  let d := (1/8)*min (1/(512*A)) (c/Real.exp 1)
  have pos : 0 < d := by unfold d; positivity
  obtain ⟨R,hr'⟩ := exists_gt (max 2 (4*(1+513*c*Real.exp 1)/d))
  have gap := (div_lt_iff₀ pos).mp ((le_max_right _ _).trans_lt hr')
  have hR := ((le_max_left _ _).trans_lt hr').le
  refine ⟨l,r,hl,hr,span,D,hd,G,A,R,S,le_rfl,hR,sub,mass,?_⟩
  intro y hy
  have fy := G.sub (sub hy)
  have one := mem_sphere_zero_iff_norm.mp (deficit.2.2.1 fy)
  obtain ⟨bd,poles,_⟩ := deficit.2.2.2.1 y fy
  obtain ⟨α,pα,small,ax⟩ := axis y bd
  obtain ⟨U,W,shear,flip,ab,ba,swap⟩ := charts y one
  obtain ⟨real,rev,a,ha,comp⟩ := test y hy
  have ra := front_chart hd poles U
  have rb := front_chart hd rev W
  have ratio := comp _ U.pole _ W.pole (chart_peak hd U) (chart_peak hd W)
  refine ⟨one,δ,M,a,c,U,W,pd,shear,flip,ra,fun _ => rb,⟨ha.1.le,ha.2⟩,ratio,pc,gap,?_⟩
  intro s t w τ z ht hw band sector
  rw [ite_eq_right ha.1.ne']
  intro zeros
  right
  left
  have large : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun j => (band j).1) tendsto_natCast_atTop_atTop
  have good : ∀ᶠ j in atTop, GoodScale (surface (body hd)) (512*A) R y (s j) ∧
      c/Real.exp 1*Real.exp (-(s j)) ≤ c/(w j).im ∧
      c/(w j).im ≤ 513*c*Real.exp 1*Real.exp (-(s j)) := by
    filter_upwards [sector] with j hj
    exact ⟨(band j).2.1,frequency_height pc (band j).2.2.1 (band j).2.2.2 hj⟩
  have scale := scale_axis (r := Liu.axis r) pc pα (by unfold c; linarith)
    (show Liu.axis (l + G.x y • r) = (α:ℂ) • baseAxis e y by rw [deficit.1]; exact ax)
    hw (sector.mono fun j h => (band j).2.2.2.trans_le h) τ
  have sm : Tendsto (fun j => (0:V) + τ j • Liu.axis r) atTop (𝓝 0) := by
    have aux := ht.smul (tendsto_const_nhds (x := Liu.axis r))
    have zaxis : (0:ℂ) • Liu.axis r = (0:V) := by
      ext1 x
      simp
    rw [zaxis] at aux
    simp only [zero_add]
    exact aux
  obtain ⟨H,up⟩ := real.ka.strip real.la (by positivity : 0 < 512*A) hR
    (div_pos pc (Real.exp_pos 1)) (by positivity : 0 < 513*c*Real.exp 1) gap
    one pd shear flip ra ratio ha.2 large good sm (mul_pos pc pα) scale
  have kills := zeros.common
  have limits : ComplexLimits K L e hd y := complex_limits K L e hd y
  exact limits.lift one pd ⟨shear,flip,ab,ba,swap⟩ ra rb ha ratio real zeros
    (phase_selection _ (B := H) (up.mono fun j hj => hj (kills j).1 (kills j).2))
    sm (mul_pos pc pα) scale

theorem ResidualProjection.direction (res : ResidualProjection K L P (summand b))
    (hK : Body K) (hL : Body L) (sum : K = P+summand b) (diff : L = P-summand b) :
    DirectionTest K L b := by
  obtain ⟨_,e,ker,hd,B,G,θ,d,origins⟩ := res
  obtain ⟨x,hx⟩ := hK.full.mono interior_subset
  rw [sum] at hx
  obtain ⟨_,_,q,hq,_⟩ := hx
  obtain ⟨ka,la,positive⟩ := origins q hq
  have real := positive_contacts_ae hK hL sum diff ker d q ka la positive
  apply unshift_test hK hL (q := q)
  apply ScaledAt.fixed
  let S := {n ∈ G.start | PositiveContact (move K q) (move L (-q)) e hd n}
  refine positive_test ker d (S := S) (fun _ h => h.1) ?_ (fun _ h => h.2)
  intro z
  apply G.mass
  have null := ae_iff.mp real
  rw [Measure.restrict_apply' G.compact.measurableSet] at null
  apply measure_mono_null _ (measure_union_null z null)
  intro n hn
  by_cases h : PositiveContact (move K q) (move L (-q)) e hd n
  · exact .inl ⟨hn,h⟩
  exact .inr ⟨h,hn⟩

/-- A rank-four summand and an asymmetric quotient suffice. No assumption
on the selected rates, surface measure or regularity of the fibres is needed. -/
theorem direction_of_asymmetric_quotient (hK : Body K) (hL : Body L)
    (sum : K = P + summand b) (diff : L = P - summand b)
    (k : IsCompact P) (cv : Convex ℝ P) (rank : Module.finrank ℝ (directions (summand b)) = 4)
    (asym : ¬ HasCentre ((directions (summand b)).mkQ '' K)) :
    DirectionTest K L b :=
  (direction_or_residual hK hL sum diff k cv rank asym).elim id
    (fun r => r.direction hK hL sum diff)

end Matheron.Contact.Facet
