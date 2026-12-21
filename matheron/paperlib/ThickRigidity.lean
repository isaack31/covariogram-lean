import FibreRigidity
import FibreDiscs
import SixBridge
import FirstCurve

/-! A transverse sweep at a generic first contact is impossible.
The selected rate forces exponential growth relative to the leading
coefficient. The same row divides a fibre transform, so the two real
rays obey subexponential bounds. -/
open Set MeasureTheory Filter Polynomial Module Matheron.Contact Matheron.Liu
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X₂ × X₄))
variable {K L P Q : Set E} {f g : V → ℂ} {p q : E}

theorem actual_jet (hK : Body K) (div : TransformDivisor K g)
    (an : AnalyticOnNhd ℂ g univ) (e : Frame)
    (proj : ∀ z : E, (e z).1 = 0 ↔ z ∈ directions P)
    (eg : UniformExpansion (recentered g q) {i | ∀ z ∈ directions P, i z = 0}) (m : X₂) :
    ∃ l, Along (recentered g q) (baseAxis e m) l ∧
      lineJet (recentered g q) l (baseAxis e m) 0 ≠ 0 := by
  have uni : UniformExpansion (recentered g q) {baseAxis e m} := by
    obtain ⟨d,h⟩ := eg
    refine ⟨d,fun i hi => h i ?_⟩
    rw [mem_singleton_iff.mp hi]
    intro z hz
    change (⟪m,(e z).1⟫:ℂ) = 0
    rw [(proj z).mpr hz,inner_zero_right,Complex.ofReal_zero]
  obtain ⟨l,expan,i,hi,v,nz⟩ := effective_degree uni ((div.recenter q).unit hK) (singleton_nonempty _)
  rw [mem_singleton_iff.mp hi] at nz
  have ag : Along (recentered g q) (baseAxis e m) l := expan _ rfl
  exact ⟨l,ag,ag.top_at_origin hK (div.recenter q) (analytic_recentered an q)
    (baseAxis_real e m) nz⟩

private theorem separate_span {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] {T : Set Y} {a : Y} (bad : a ∉ Submodule.span ℝ T) :
    ∃ z : Y, (∀ t ∈ T, ⟪z,t⟫ = 0) ∧ ⟪z,a⟫ ≠ 0 := by
  by_contra! h
  apply bad
  rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ T)]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro z hz
  exact h z fun t ht => ((Submodule.span ℝ T).mem_orthogonal' z).mp hz t (Submodule.subset_span ht)

/-- Every linear functional that varies on the first section forces
a cancellation on its complex line, with the same two contacts. -/
def LineCancellations {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (C : Set Y) (J : Set (X₂ × Y)) : Prop :=
  ∀ (u : X₂) (T : Set Y) (s d : Y), IsCompact T → fits J T →
    tightFace J T u s → tightFace J T (-u) d →
    ∀ ξ : Y →L[ℝ] ℝ, (∃ a ∈ C, ∃ b ∈ C, ξ a ≠ ξ b) →
      ∃ z : ℂ, phaseCancels J u s d (z • (Complex.ofRealCLM.comp ξ))

def NoCrossing (P Q : Set E) (π₀ : E →ₗ[ℝ] X₂)
    (σ : E →ₗ[ℝ] ↥(commonPlane P Q)) (q₀ : E) : Prop :=
  ∀ (u : X₂) (C T : Set ↥(commonPlane P Q)) (a s d : commonPlane P Q),
  sectionAt Q (commonPlane P Q) q₀ = sweep C a 1 →
  IsCompact C → Convex ℝ C → C.Nonempty →
  IsCompact T → Convex ℝ T → 0 ∈ T → T.Nontrivial →
  0 < volume.real (sweep T a 1) → fits (thickChart P π₀ σ C) T →
  tightFace (thickChart P π₀ σ C) T u s → tightFace (thickChart P π₀ σ C) T (-u) d →
  a ∈ Submodule.span ℝ T

/-- The good slopes can be chosen before either of the two remaining
coordinate maps, the compact core, the template and its face shifts. -/
def ContactLines (hK : Body K) (P Q : Set E) : Prop :=
  ∀ e : Frame, (∀ z : E, (e z).1 = 0 ↔ z ∈ directions P) →
    ∀ᶠ r in residual ℝ, ∀ α : ℝ, α ≠ 0 →
      let m := α • (unit2 0 + r • unit2 1)
      ∃ x ∈ Prod.fst '' (e '' K),
        (∀ y ∈ Prod.fst '' (e '' K), ⟪m,y⟫ = (frame_body e hK).support 0 m → y = x) ∧
        ∀ p₀ ∈ P, ∀ q₀ ∈ Q, (e (p₀+q₀)).1 = x →
        ∀ (π₀ : E →ₗ[ℝ] X₂) (σ : E →ₗ[ℝ] ↥(commonPlane P Q)),
        LinearMap.ker π₀ = directions Q → (∀ z : commonPlane P Q, σ z = z) →
        let C := sectionAt Q (commonPlane P Q) q₀
        LineCancellations C (thickChart P π₀ σ C)

/-- The volume limit in a BaseContact is enough, even for an isolated
normal outside the residual set of the generic limit theorem. -/
def LinesAtContacts (K P Q : Set E) : Prop :=
  ∀ c : BaseContact K, (∀ z, (c.frame z).1 = 0 ↔ z ∈ directions P) →
    ∀ p₀ ∈ P, ∀ q₀ ∈ Q, (c.frame (p₀+q₀)).1 = c.x →
    ∀ (π₀ : E →ₗ[ℝ] X₂) (σ : E →ₗ[ℝ] ↥(commonPlane P Q)),
    LinearMap.ker π₀ = directions Q → (∀ z : commonPlane P Q, σ z = z) →
    let C := sectionAt Q (commonPlane P Q) q₀
    LineCancellations C (thickChart P π₀ σ C)

theorem LinesAtContacts.generic (lines : LinesAtContacts K P Q)
    (hK : Body K) (sum : K = P+Q) : ContactLines hK P Q := by
  intro e proj
  have cv : Convex ℝ (e '' K) := hK.convex.linear_image e.toLinearEquiv.toLinearMap
  filter_upwards [generic_section_mean (hK.compact.image e.continuous) cv (frame_body e hK)]
    with r hr b nb m
  obtain ⟨x,hx,face,avg⟩ := hr b nb
  refine ⟨x,hx,face,?_⟩
  have pos : 0 < fibreVolume (e '' K) x := by
    obtain ⟨_,⟨z,hz,rfl⟩,rfl⟩ := hx
    rw [sum] at hz
    obtain ⟨p₀,hp,q₀,hq,rfl⟩ := hz
    exact sum_fibre_pos hK sum proj hp hq rfl
  exact lines ⟨e,m,x,frame_body e hK,face,pos,avg⟩ proj

theorem lines_at_contacts (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    {j : ℕ → ℕ} {B : C(E,ℝ)} (hj : StrictMono j) (growth : AxisGrowth g j B)
    (peak : ∀ y, ∃ z ∈ P, ⟪y,z⟫ = B y) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (dim : finrank ℝ (commonPlane P Q) = 2)
    (ef : UniformExpansion (recentered f p) {i | ∀ z ∈ directions Q, i z = 0})
    (eg : UniformExpansion (recentered g q) {i | ∀ z ∈ directions P, i z = 0}) :
    LinesAtContacts K P Q := by
  intro c proj
  let e := c.frame
  let m := c.dir
  have pos := c.pos
  have lim := shifted_fibre_limit e hK c.body m c.x c.unique c.pos c.avg
  obtain ⟨n,fexp⟩ := ef
  have div : TransformDivisor K g := ⟨f,fact.analyticA,fun v => (fact.left v).trans (mul_comm _ _)⟩
  obtain ⟨l,ag,nz⟩ := actual_jet hK div fact.analyticB e proj eg m
  intro p₀ hp q₀ hq hx π₀ σ ker ret C u T s d kt all plus minus ξ width
  rw [← hx] at pos lim
  obtain ⟨a,ha,b₀,hb,diff⟩ := width
  by_contra! clear
  let ℓ := Complex.ofRealCLM.comp ξ
  let w := (InnerProductSpace.toDual ℝ E).symm (ξ.comp σ.toContinuousLinearMap)
  have hw (z : E) : Liu.axis w z = ℓ (σ z) := by
    change (⟪w,z⟫:ℂ) = _
    unfold w
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have transverse : ⟪w,(a:E)-(b₀:E)⟫ ≠ 0 := by
    unfold w
    rw [InnerProductSpace.toDual_symm_apply]
    change ξ (σ ((a:E)-(b₀:E))) ≠ 0
    rwa [map_sub,ret,ret,map_sub,sub_ne_zero]
  let i := (Liu.axis u).comp π₀.toContinuousLinearMap
  have hi (z : E) : i z = (⟪u,π₀ z⟫:ℂ) := rfl
  have af : Along (recentered f p) i n := by
    refine fexp i (fun z hz => ?_)
    rw [hi,show π₀ z = 0 from LinearMap.mem_ker.mp (ker.symm ▸ hz),inner_zero_right,
      Complex.ofReal_zero]
  obtain ⟨b,link⟩ := fibre_coordinates proj dim ker ret
  have image := fibre_thick_image sum proj ker ret hp hq rfl link
  have kc : IsCompact (thickChart P π₀ σ C) := by
    unfold C
    rw [image]
    exact (sec4_compact (hK.compact.image e.continuous) _).image (by fun_prop)
  have nc : C.Nonempty := ⟨a,ha⟩
  have base : Body (Prod.fst '' (thickChart P π₀ σ C)) := by
    rw [thick_base nc]
    exact projected_body hK sum k v dq ker
  have h₁ (z : X₄) : i (e.symm (0,z)) = (⟪u,(b z).1⟫:ℂ) := by
    rw [link]
    exact hi _
  have h₂ (z : X₄) : Liu.axis w (e.symm (0,z)) = ℓ (b z).2 := by
    rw [link]
    exact hw _
  obtain ⟨R,c,_,coef,same,row⟩ := rigid_fibre_of_no_cancellation hK fact e m (e (p₀+q₀)).1
    pos lim af ag nz b _ image h₁ h₂ base kc kt all plus minus clear
  let ε := |⟪w,(a:E)-(b₀:E)⟫|/4
  have pt := abs_pos.mpr transverse
  have pe : 0 < ε := div_pos pt (by norm_num)
  have growth' : rowExcess R ε :=
    row_width hK hL fact hj growth ag (baseAxis_real e m) sum proj peak hp hq
      (fun z => (same z).2.2) row ha hb (by unfold ε; linarith only [pt])
  refine no_fibre_excess e hK pos (i := i) (w := w) (fun _ => rfl) ?_
    (fun z => (same z).2.1) (fun z => (same z).1) coef pe growth'
  intro t z zero
  have eq := row t z
  dsimp only at eq
  rw [zero,mul_zero] at eq
  have vz := (mul_eq_zero.mp eq).resolve_right (Complex.exp_ne_zero _)
  exact (div_eq_zero_iff.mp vz).resolve_right (Complex.ofReal_ne_zero.mpr pos.ne')

theorem contact_lines (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    {j : ℕ → ℕ} {B : C(E,ℝ)} (hj : StrictMono j) (growth : AxisGrowth g j B)
    (peak : ∀ y, ∃ z ∈ P, ⟪y,z⟫ = B y) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (dim : finrank ℝ (commonPlane P Q) = 2)
    (ef : UniformExpansion (recentered f p) {i | ∀ z ∈ directions Q, i z = 0})
    (eg : UniformExpansion (recentered g q) {i | ∀ z ∈ directions P, i z = 0}) :
    ContactLines hK P Q := by
  exact (lines_at_contacts hK hL fact hj growth peak sum k v dq dim ef eg).generic hK sum

/-- The good slopes can be chosen before either of the two remaining
coordinate maps, the compact core, the template and its face shifts. -/
def NoTransverse (hK : Body K) (P Q : Set E) : Prop :=
  ∀ e : Frame, (∀ z : E, (e z).1 = 0 ↔ z ∈ directions P) →
    ∀ᶠ r in residual ℝ, ∀ α : ℝ, α ≠ 0 →
      let m := α • (unit2 0 + r • unit2 1)
      ∃ x ∈ Prod.fst '' (e '' K),
        (∀ y ∈ Prod.fst '' (e '' K), ⟪m,y⟫ = (frame_body e hK).support 0 m → y = x) ∧
        ∀ p₀ ∈ P, ∀ q₀ ∈ Q, (e (p₀+q₀)).1 = x →
        ∀ (π₀ : E →ₗ[ℝ] X₂) (σ : E →ₗ[ℝ] ↥(commonPlane P Q)),
        LinearMap.ker π₀ = directions Q → (∀ z : commonPlane P Q, σ z = z) →
        NoCrossing P Q π₀ σ q₀

theorem LineCancellations.no_crossing
    (hK : Body K) (sum : K = P+Q) (k : IsCompact P) (v : Convex ℝ P)
    (dq : finrank ℝ (directions Q) = 4) (dim : finrank ℝ (commonPlane P Q) = 2)
    {q₀ : E} {π₀ : E →ₗ[ℝ] X₂} {σ : E →ₗ[ℝ] ↥(commonPlane P Q)}
    (ker : LinearMap.ker π₀ = directions Q) (ret : ∀ z : commonPlane P Q, σ z = z)
    (force : LineCancellations (sectionAt Q (commonPlane P Q) q₀)
      (thickChart P π₀ σ (sectionAt Q (commonPlane P Q) q₀))) :
    NoCrossing P Q π₀ σ q₀ := by
  intro u C T a s d shape kc vc nc kt vt o two area all plus minus
  by_contra bad
  obtain ⟨v₀,hv₀,non⟩ := separate_span bad
  rw [shape,thick_sweep] at force
  obtain ⟨z,hz⟩ := (show C.Nonempty from nc)
  have width : ∃ t ∈ sweep C a 1, ∃ b ∈ sweep C a 1, innerSL ℝ v₀ t ≠ innerSL ℝ v₀ b := by
    refine ⟨z+a,⟨1,⟨zero_le_one,le_rfl⟩,by simpa using hz⟩,
      z,⟨0,⟨le_rfl,zero_le_one⟩,by simpa using hz⟩,?_⟩
    change ⟪v₀,z+a⟫ ≠ ⟪v₀,z⟫
    rwa [inner_add_right,ne_eq,add_eq_left]
  obtain ⟨ω,hω⟩ := force u (sweep T a 1) s d (sweep_compact kt _ _)
    (all.swept a) (plus.swept a) (minus.swept a) (innerSL ℝ v₀) width
  obtain ⟨y,hy,full⟩ := thick_interior hK sum v dq dim ker ret nc
  have base : Body (Prod.fst '' (thickChart P π₀ σ C)) := by
    rw [thick_base nc]
    exact projected_body hK sum k v dq ker
  refine no_transverse_cancellation base (thick_compact k kc) (thick_convex v vc)
    dim hy full kt vt o two area all plus minus ?_ hω
  intro t ht
  change ω * (⟪v₀,t⟫:ℂ) = 0
  simp [hv₀ t ht]

theorem ContactLines.noTransverse {hK : Body K} (lines : ContactLines hK P Q)
    (sum : K = P+Q) (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (dim : finrank ℝ (commonPlane P Q) = 2) : NoTransverse hK P Q := by
  intro e proj
  filter_upwards [lines e proj] with r hr α nzα m
  obtain ⟨x,hx,face,test⟩ := hr α nzα
  refine ⟨x,hx,face,?_⟩
  intro p₀ hp q₀ hq pt π₀ σ ker ret
  exact LineCancellations.no_crossing hK sum k v dq dim ker ret (test p₀ hp q₀ hq pt π₀ σ ker ret)

theorem no_transverse_sweep (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    {j : ℕ → ℕ} {B : C(E,ℝ)} (hj : StrictMono j) (growth : AxisGrowth g j B)
    (peak : ∀ y, ∃ z ∈ P, ⟪y,z⟫ = B y) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (dim : finrank ℝ (commonPlane P Q) = 2)
    (ef : UniformExpansion (recentered f p) {i | ∀ z ∈ directions Q, i z = 0})
    (eg : UniformExpansion (recentered g q) {i | ∀ z ∈ directions P, i z = 0}) :
    NoTransverse hK P Q := by
  exact (contact_lines hK hL fact hj growth peak sum k v dq dim ef eg).noTransverse sum k v dq dim

end Matheron.Boundary
