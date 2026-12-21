import JetBound
import FibreSupport

/-! The growth of the constant term of a polynomial row controls
the whole exposed fibre. The upper rate of the complementary jet
is taken from the logarithmic grid of the selected factorization. -/
open Set MeasureTheory Filter Matheron.Contact Matheron.Liu
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

variable {K L : Set E} {f g : V → ℂ} {m : V} {e : Frame}
    {p q v : E} {x : X} {d : ℕ} {a b : C(E,ℝ)} {k : ℕ → ℕ} {F : ℝ → ℂ}

/-- The restriction to a real ray of the first polynomial row at
horizontal frequency zero. -/
def realRow (e : Frame) (K : Set E) (x : X) (p q v : E) (g : V → ℂ)
    (m : V) (d : ℕ) (F : ℝ → ℂ) :=
  ∀ t : ℝ, let η := axis (t • v)
    fibreIntegral (e '' K) (fibreWeight e η) x / (fibreVolume (e '' K) x : ℂ) *
      Complex.exp (-(η (p+q))) = reversedJet (recentered g q) m d 0 η * F t

def rateBound (F : ℝ → ℂ) (r : ℝ) :=
  ∃ D : ℝ, ∀ᶠ t : ℝ in atTop, ‖F t‖ ≤ Real.exp (D + r*t)

theorem realRow.support (row : realRow e K x p q v g m d F)
    (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (hk : StrictMono k) (growth : AxisGrowth g k b)
    (ag : Along (recentered g q) m d) (real : ∃ w, m = Liu.axis w)
    (pos : 0 < fibreVolume (e '' K) x) {r : ℝ} (upper : rateBound F r)
    {z : E} (hz : z ∈ K) (ex : (e z).1 = x) :
    ⟪v,z⟫ ≤ ⟪v,p⟫ + b v + r := by
  obtain ⟨A,ax,lim⟩ := growth.recenter q
  obtain ⟨B,hB⟩ := ag.jet_bound real ((fact.shift_bounds hK hL).2.recenter q)
  obtain ⟨D,hD⟩ := upper
  by_contra! gap
  obtain ⟨s,lo,hi⟩ := exists_between gap
  obtain ⟨M,hM⟩ := fibre_lower e hK pos hz ex hi
  have cmp : s - ⟪v,p+q⟫ - r ≤ (b - tiltRate q) v := by
    refine rate_le_of_growth (C := B + D - M) hk lim ?_
    filter_upwards [hD,eventually_ge_atTop (0:ℝ)] with t ht pt
    have low := mul_le_mul_of_nonneg_right (hM t pt)
      (norm_nonneg (Complex.exp (-(axis (t • v) (p+q)))))
    have top := mul_le_mul (hB (t • v)) ht (norm_nonneg _) (by positivity)
    rw [← norm_mul,row t,norm_mul,Complex.norm_exp] at low
    have bd := low.trans top
    rw [ax,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_add,
      ← Real.exp_add,← Real.exp_add,Real.exp_le_exp] at bd
    change M+s*t+(-((⟪t • v,p+q⟫:ℂ))).re ≤ _ at bd
    rw [Complex.neg_re,Complex.ofReal_re,real_inner_smul_left] at bd
    linarith only [bd]
  change s - ⟪v,p+q⟫ - r ≤ b v - ⟪v,q⟫ at cmp
  rw [inner_add_right] at cmp
  linarith only [lo,cmp]


theorem summand_attains (hK : Body K) (sum : K = summand b + summand a)
    (rates : ∀ w, hK.support 0 w = a w + b w) (v : E) :
    ∃ z ∈ summand b, ⟪v,z⟫ = b v := by
  obtain ⟨z,hz,h,_⟩ := hK.max_support 0 v
  rw [sum] at hz
  obtain ⟨y,hy,w,hw,rfl⟩ := hz
  rw [sub_zero,inner_add_right] at h
  have t : hK.support 0 v = ⟪v,y⟫ + ⟪v,w⟫ := h
  rw [rates] at t
  refine ⟨y,hy,?_⟩
  have iy : ⟪v,y⟫ ≤ b v := by rw [real_inner_comm]; exact hy v
  have iw : ⟪v,w⟫ ≤ a v := by rw [real_inner_comm]; exact hw v
  linarith only [t,iy,iw]

variable {P Q : Set E} {p₀ q₀ : E}

theorem realRow.section (row : realRow e K (e (p₀+q₀)).1 p q v g m d F)
    (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (hk : StrictMono k) (growth : AxisGrowth g k b)
    (ag : Along (recentered g q) m d) (real : ∃ w, m = Liu.axis w)
    (sum : K = P+Q) (proj : ∀ z : E, (e z).1 = 0 ↔ z ∈ directions P)
    (peak : ∃ y ∈ P, ⟪v,y⟫ = b v) (hp : p₀ ∈ P) (hq : q₀ ∈ Q)
    {r : ℝ} (upper : rateBound F r) :
    ∀ z ∈ sectionAt Q (commonPlane P Q) q₀, ⟪v,q₀+(z:E)⟫ ≤ ⟪v,p⟫ + r := by
  intro z hz
  obtain ⟨y,hy,top⟩ := peak
  have py : y-p₀ ∈ directions P := Submodule.subset_span ⟨y,hy,p₀,hp,rfl⟩
  have mem : y+(q₀+(z:E)) ∈ K := by rw [sum]; exact ⟨y,hy,_,hz,rfl⟩
  have ex : (e (y+(q₀+(z:E)))).1 = (e (p₀+q₀)).1 := by
    rw [← sub_eq_zero,← Prod.fst_sub,← map_sub,proj,
      show y+(q₀+(z:E))-(p₀+q₀) = (y-p₀)+(z:E) by abel]
    exact (directions P).add_mem py z.property.1
  have le := row.support hK hL fact hk growth ag real (sum_fibre_pos hK sum proj hp hq rfl)
    upper mem ex
  rw [inner_add_right,top] at le
  linarith only [le]

end Matheron.Boundary
