import IrreducibleSix

open Set Module
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron
open Fibre

/-- An asymmetric convex body can live neither in a point nor in a line. -/
theorem AsymmetricBody.two_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {A : Set X} (a : AsymmetricBody A) : 2 ≤ finrank ℝ X := by
  rcases subsingleton_or_nontrivial X with hs | hn
  · exact (a.asymmetric ⟨0,fun x => by
      rw [show (0 : X) - x = x from Subsingleton.elim _ _]⟩).elim
  have pos : 0 < finrank ℝ X := finrank_pos_iff.mpr hn
  by_contra! h
  have d : finrank ℝ X = 1 := by omega
  let e : X ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ (by simpa using d)
  have bad := no_centre_image a.asymmetric e e.toLinearMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 0
    (by intro x _; simp)
  exact bad (segment_centre (a.compact.image e.toLinearMap.continuous_of_finiteDimensional)
    (a.convex.linear_image e.toLinearMap) ((a.full.mono interior_subset).image e.toLinearMap))

local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L : Set E₆}

/-- The products in Corollary 59, with the smaller factor first and
the two possible choices of reflected factor in the same coordinates. -/
def SixProducts (K L : Set E₆) : Prop :=
  ∃ (X Y : Submodule ℝ E₆) (_ : IsCompl X Y) (e : E₆ ≃ₗ[ℝ] (X × Y))
    (A : Set X) (B : Set Y) (s t : X × Y),
    ((finrank ℝ X = 2 ∧ finrank ℝ Y = 4) ∨ (finrank ℝ X = 3 ∧ finrank ℝ Y = 3)) ∧
    AsymmetricBody A ∧ AsymmetricBody B ∧ (fun x => e x - s) '' K = A ×ˢ B ∧
    ((fun x => e x - t) '' L = A ×ˢ (-B) ∨ (fun x => e x - t) '' L = (-A) ×ˢ B)

theorem productPair_iff_sixProducts : ProductPair K L ↔ SixProducts K L := by
  constructor
  · rintro ⟨X,Y,c,e,A,B,s,t,a,b,k,l⟩
    have d := e.finrank_eq
    rw [finrank_euclideanSpace_fin,finrank_prod] at d
    have x := a.two_le
    have y := b.two_le
    by_cases h : finrank ℝ X ≤ finrank ℝ Y
    · exact ⟨X,Y,c,e,A,B,s,t,by omega,a,b,k,Or.inl l⟩
    · let r := LinearEquiv.prodComm ℝ X Y
      exact ⟨Y,X,c.symm,e.trans r,B,A,r s,r t,by omega,b,a,swap_product k,Or.inr (swap_product l)⟩
  · rintro ⟨X,Y,c,e,A,B,s,t,_,a,b,k,l|l⟩
    · exact ⟨X,Y,c,e,A,B,s,t,a,b,k,l⟩
    · let r := LinearEquiv.prodComm ℝ X Y
      exact ⟨Y,X,c.symm,e.trans r,B,A,r s,r t,b,a,swap_product k,swap_product l⟩

/-- The converse direction of Corollary 59 is unconditional. -/
theorem SixProducts.ambiguity (p : SixProducts K L) :
    covariogram K = covariogram L ∧ ¬ Equivalent K L :=
  (productPair_iff_sixProducts.mpr p).ambiguity

theorem sixProducts_iff_splits (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L) :
    SixProducts K L ↔ Splits (K-K) :=
  productPair_iff_sixProducts.symm.trans (productPair_iff_splits hK hL eq bad)

/-- The growth rate on the horizontal plane is the linear form of
any point of the summand. It need not vanish before translation. -/
theorem rate_on_orthogonal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set E} {a b : C(E,ℝ)} (hD : Body D) (sum : D = summand a + summand b)
    (rates : ∀ u, hD.support 0 u = a u + b u) {q u : E} (hq : q ∈ summand b)
    (hu : u ∈ (directions (summand b))ᗮ) : b u = ⟪u,q⟫ := by
  obtain ⟨x,hx,e,_⟩ := hD.max_support 0 u
  rw [sum] at hx
  obtain ⟨p,hp,y,hy,rfl⟩ := hx
  rw [sub_zero,inner_add_right] at e
  have t : hD.support 0 u = ⟪u,p⟫ + ⟪u,y⟫ := e
  rw [rates] at t
  have z := ((directions (summand b)).mem_orthogonal' u).mp hu (y-q)
    (Submodule.subset_span ⟨y,hy,q,hq,rfl⟩)
  rw [inner_sub_right] at z
  have pa : ⟪u,p⟫ ≤ a u := by rw [real_inner_comm]; exact hp u
  have yb : ⟪u,y⟫ ≤ b u := by rw [real_inner_comm]; exact hy u
  linarith only [t,z,pa,yb]

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "W" => (V →L[ℝ] ℂ)

def tiltRate (q : V) : C(V,ℝ) := ⟨fun u => ⟪u,q⟫, continuous_id.inner continuous_const⟩

def recentered (g : W → ℂ) (q : V) (z : W) := g z * Complex.exp (-(z q))

theorem analytic_recentered {g : W → ℂ} (hg : AnalyticOnNhd ℂ g univ) (q : V) :
    AnalyticOnNhd ℂ (recentered g q) univ :=
  hg.mul (((Liu.evalDual q).analyticOnNhd univ).neg.cexp)

/-- Removing the exponential tilt preserves the exact subsequence. -/
theorem Liu.AxisGrowth.recenter {g : W → ℂ} {k : ℕ → ℕ} {b : C(V,ℝ)}
    (h : Liu.AxisGrowth g k b) (q : V) :
    Liu.AxisGrowth (recentered g q) k (b - tiltRate q) := by
  obtain ⟨G,ax,lim⟩ := h
  have fixed (s : Scales) (u : V) : s.rate (tiltRate q) u = tiltRate q u := by
    rw [Scales.rate_apply]
    refine (s.congr (g := fun _ => tiltRate q u) ?_).trans (s.const _)
    intro t ht
    change (⟪t • u,q⟫ - ⟪(0 : V),q⟫) / t = ⟪u,q⟫
    rw [inner_zero_left,sub_zero,real_inner_smul_left,mul_div_cancel_left₀ _ ht.ne']
  refine ⟨G - tiltRate q, ?_, ?_, ?_⟩
  · intro u
    change g (Liu.axis u) * Complex.exp (-(⟪u,q⟫ : ℂ)) = ↑(Real.exp (G u - ⟪u,q⟫))
    rw [ax,Complex.ofReal_exp,Complex.ofReal_exp,← Complex.exp_add,Complex.ofReal_sub,sub_eq_add_neg]
  · intro u
    simp only [Scales.rate_sub,ContinuousMap.sub_apply,fixed]
    exact (lim.conv u).sub_const _
  · intro t ht u
    change b (t • u) - ⟪t • u,q⟫ = t * (b u - ⟪u,q⟫)
    rw [lim.scale t ht,real_inner_smul_left,mul_sub]

/-- Tie the entire function and the vanishing growth rate to a specified
summand. The same choice of k is used on both sides. -/
def CenteredGrowth (f : W → ℂ) (k : ℕ → ℕ) (a : C(V,ℝ)) : Prop :=
  ∀ p ∈ summand a, Liu.AxisGrowth (recentered f p) k (a - tiltRate p) ∧
    ∀ u ∈ (directions (summand a))ᗮ, (a - tiltRate p) u = 0

/-- Any exception to Corollary 59 gives a selected common plane with
two normalized factors from one and the same factorization. -/
theorem selected_six_exception (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (failure : ¬ SixProducts K L) :
    ∃ (a b : C(E₆,ℝ)) (f g : (E₆ →L[ℝ] ℂ) → ℂ) (k : ℕ → ℕ),
      PlaneOverlap K L (summand a) (summand b) ∧
      Surface.SelectedRates hK hL a b ∧ Liu.Factorization K L f g ∧ StrictMono k ∧
      Liu.AxisGrowth f k a ∧ Liu.AxisGrowth g k b ∧
      CenteredGrowth f k a ∧ CenteredGrowth g k b := by
  obtain ⟨a,b,r,h⟩ := selected_six hK hL eq bad (mt productPair_iff_sixProducts.mp failure)
  obtain ⟨f,g,k,hf,hk,x,y⟩ := r.factors
  refine ⟨a,b,f,g,k,h,r,hf,hk,x,y,?_,?_⟩
  · intro p hp
    refine ⟨x.recenter p,fun u hu => sub_eq_zero.mpr ?_⟩
    exact rate_on_orthogonal hK (h.1.sum.trans (add_comm _ _))
      (fun v => (r.rates.sum v).trans (add_comm _ _)) hp hu
  · intro q hq
    exact ⟨y.recenter q,fun u hu => sub_eq_zero.mpr
      (rate_on_orthogonal hK h.1.sum r.rates.sum hq hu)⟩

end Matheron
