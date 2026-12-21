import RowSupport

/-! A transverse displacement forces exponential growth of the constant
term relative to the leading coefficient on at least one real ray. -/
open Set MeasureTheory Filter Polynomial Matheron.Contact Matheron.Liu
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X₂ × X₄))
variable {K L P Q : Set E} {f g : V → ℂ} {m i : V} {e : Frame}
    {p q p₀ q₀ v : E} {d : ℕ} {a b : C(E,ℝ)} {k : ℕ → ℕ}
    {R : ℂ → ℂ[X]} {c : ℂ}

/-- Along one ray the relative size exceeds the given exponential
at arbitrarily large arguments. -/
def rowExcess (R : ℂ → ℂ[X]) (ε : ℝ) :=
    (∃ᶠ t : ℝ in atTop, Real.exp (ε*t) * ‖(R t).leadingCoeff‖ < ‖(R t).eval 0‖) ∨
    (∃ᶠ t : ℝ in atTop, Real.exp (ε*t) * ‖(R (-(t:ℂ))).leadingCoeff‖ < ‖(R (-(t:ℂ))).eval 0‖)

theorem rowExcess.positive_degree {ε : ℝ} (h : rowExcess R ε) (pe : 0 ≤ ε)
    (same : ∀ z, (R z).natDegree = (R 0).natDegree) : 0 < (R 0).natDegree := by
  by_contra! no
  have cmp (t : ℝ) (pt : 0 ≤ t) (z : ℂ) :
      ‖(R z).eval 0‖ ≤ Real.exp (ε*t) * ‖(R z).leadingCoeff‖ := by
    have eq := Polynomial.eq_C_of_natDegree_eq_zero ((same z).trans (Nat.eq_zero_of_le_zero no))
    rw [eq,eval_C,leadingCoeff_C]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr (mul_nonneg pe pt))
  rcases h with h|h
  · obtain ⟨t,ht,pt⟩ := (h.and_eventually (eventually_ge_atTop 0)).exists
    exact ht.not_ge (cmp t pt t)
  · obtain ⟨t,ht,pt⟩ := (h.and_eventually (eventually_ge_atTop 0)).exists
    exact ht.not_ge (cmp t pt (-(t:ℂ)))

private theorem leading_bound {ε : ℝ} {w : ℝ → ℂ} {r : ℝ}
    (lead : ∀ z, (R z).leadingCoeff = (R 0).leadingCoeff * Complex.exp (c*z))
    (rate : ∀ t, (c * w t).re = r*t)
    (small : ∀ᶠ t : ℝ in atTop, ‖(R (w t)).eval 0‖ ≤ Real.exp (ε*t) * ‖(R (w t)).leadingCoeff‖) :
    rateBound (fun t => (R (w t)).eval 0) (ε+r) := by
  refine ⟨‖(R 0).leadingCoeff‖,?_⟩
  filter_upwards [small] with t ht
  refine ht.trans ?_
  rw [lead,norm_mul,Complex.norm_exp,rate,add_mul,add_comm ‖_‖,add_assoc,Real.exp_add,
    Real.exp_add]
  have h := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp ‖(R 0).leadingCoeff‖)
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq
    (mul_comm _ _)) (Real.exp_pos _).le

theorem row_width (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (hk : StrictMono k) (growth : AxisGrowth g k b)
    (ag : Along (recentered g q) m d) (real : ∃ w, m = Liu.axis w)
    (sum : K = P+Q) (proj : ∀ z : E, (e z).1 = 0 ↔ z ∈ directions P)
    (peak : ∀ w, ∃ y ∈ P, ⟪w,y⟫ = b w) (hp : p₀ ∈ P) (hq : q₀ ∈ Q)
    (lead : ∀ z, (R z).leadingCoeff = (R 0).leadingCoeff * Complex.exp (c*z))
    (row : ∀ t z : ℂ, let η := t • i + z • Liu.axis v
      fibreIntegral (e '' K) (fibreWeight e η) (e (p₀+q₀)).1 /
          (fibreVolume (e '' K) (e (p₀+q₀)).1 : ℂ) * Complex.exp (-(η (p+q))) =
        reversedJet (recentered g q) m d 0 η * (R z).eval t)
    {z y : commonPlane P Q} (hz : z ∈ sectionAt Q (commonPlane P Q) q₀)
    (hy : y ∈ sectionAt Q (commonPlane P Q) q₀) {ε : ℝ}
    (gap : 2*ε < |⟪v,(z:E)-(y:E)⟫|) :
    rowExcess R ε := by
  have sm : (0:ℂ) • i = 0 := by ext1 z; exact zero_mul _
  have pos : realRow e K (e (p₀+q₀)).1 p q v g m d (fun t => (R t).eval 0) := by
    intro t
    simpa only [sm,zero_add,axis_scale] using row 0 t
  have neg : realRow e K (e (p₀+q₀)).1 p q (-v) g m d (fun t => (R (-(t:ℂ))).eval 0) := by
    intro t
    have e : (-(t:ℂ)) • Liu.axis v = Liu.axis (t • (-v)) := by
      rw [← Complex.ofReal_neg,axis_scale,neg_smul,smul_neg]
    simpa only [sm,zero_add,e] using row 0 (-(t:ℂ))
  unfold rowExcess
  by_contra fail
  obtain ⟨pf,nf⟩ := not_or.mp fail
  have pp := leading_bound (ε := ε) (w := fun t => (t:ℂ)) (r := c.re) lead
    (fun t => by simp) ((not_frequently.mp pf).mono fun _ h => le_of_not_gt h)
  have nn := leading_bound (ε := ε) (w := fun t => -(t:ℂ)) (r := -c.re) lead
    (fun t => by simp) ((not_frequently.mp nf).mono fun _ h => le_of_not_gt h)
  have upper := pos.section hK hL fact hk growth ag real sum proj (peak _) hp hq pp
  have lower := neg.section hK hL fact hk growth ag real sum proj (peak _) hp hq nn
  have cmp (u w : commonPlane P Q) (hu : u ∈ sectionAt Q (commonPlane P Q) q₀)
      (hw : w ∈ sectionAt Q (commonPlane P Q) q₀) : ⟪v,(u:E)⟫ - ⟪v,(w:E)⟫ ≤ 2*ε := by
    have H := upper u hu
    have G := lower w hw
    rw [inner_add_right] at H
    rw [inner_neg_left,inner_neg_left,inner_add_right] at G
    linarith only [H,G]
  rw [inner_sub_right] at gap
  exact gap.not_ge (abs_le.mpr ⟨by linarith only [cmp y z hy hz],cmp z y hz hy⟩)

end Matheron.Boundary
