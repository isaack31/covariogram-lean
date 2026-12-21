import EndpointDivision
import RodPhases

/-! No leading zero of a polynomial row can persist on a period plane
of the added rod. The two opposite sections may have different lengths
and directions. Their actual areas enter the limiting identities. -/
open Set Filter MeasureTheory Polynomial Matheron.Contact Matheron.Liu Matheron.DoubleTilt
open scoped Topology Pointwise
noncomputable section
namespace Matheron.Boundary.Endpoint
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (X₂ →L[ℝ] ℂ)
variable {J : Set (X₂ × X₂)} {m a b b' c d : X₂} {w : W}

/-- Evaluate one row at a zero of its leading coefficient. The index
of the leading coefficient is the maximum degree along the whole line. -/
def RowZero (J : Set (X₂ × X₂)) (m : X₂) (w : W) : Prop :=
  ∃ (n : ℕ) (P : ℂ → ℂ[X]) (B : ℝ → ℂ → ℂ),
    (∀ z, (P z).natDegree ≤ n) ∧ (∀ j, Differentiable ℂ (fun z => (P z).coeff j)) ∧
    (∃ z, (P z).coeff n ≠ 0) ∧ (∀ t, Differentiable ℂ (B t)) ∧
    (∀ t z, phaseMean J m 0 (z • w) t = (P z).eval (t:ℂ) * B t z) ∧ (P 1).coeff n = 0

theorem RowZero.residues (hj : FullPlot J) (lp : ShiftLimit J m c a b)
    (lm : ShiftLimit J (-m) d a b') (nz : w (a+a) ≠ 0) (period : Complex.exp (w (a+a)) = 1)
    (row : RowZero (verticalSum J (rod a)) m w) :
    Residues J m c d b b' (volume.real (rod a + rod b)) (volume.real (rod a + rod b')) w := by
  obtain ⟨n,P,B,deg,coef,live,ab,eq,zero⟩ := row
  obtain ⟨H,F,G,h,an,ne,top,der,f,g,ep,em⟩ := signed_division (-c) (-d) deg coef live ab eq
  let K := verticalSum J (rod a)
  have bd (u y : X₂) (r : ℝ) :
      ∃ C, ∀ z ∈ Metric.sphere (1:ℂ) r, ∀ t, ‖phaseMean K u y (z • w) t‖ ≤ C := by
    have k : IsCompact K := hj.compact.add
      ((rod_compact a).image (LinearMap.inr ℝ X₂ X₂).continuous_of_finiteDimensional)
    have base : Body (Prod.fst '' K) := by
      rw [show K = verticalSum J (rod a) from rfl,verticalSum_base J
        (show (rod a).Nonempty from ⟨a,right_mem_segment ℝ (-a) a⟩)]
      exact hj.base_body
    obtain ⟨C,hC⟩ := phaseMean_bound k base y w (isCompact_sphere 1 r)
    exact ⟨C,fun z hz => hC z hz u⟩
  let U (v : X₂) (z : ℂ) := (volume.real (rod a + rod v) : ℂ) * uniform v (z • w)
  have du (v : X₂) : Differentiable ℂ (U v) := (differentiable_uniform v w).const_mul _
  obtain ⟨x,y,l,r,e⟩ := signed_limits
    (M := fun s z => phaseMean K m (-c) (z • w) s)
    (N := fun s z => phaseMean K (-m) (-d) (z • w) s)
    (A := fun z => uniform a (z • w)) h an ne ((top 1).trans zero) (der 1) f g ep em
    (bd m (-c)) (bd (-m) (-d)) (fun z => lp (z • w)) (fun z => lm (z • w)) (du b) (du b')
  let u := Complex.exp (w a)
  have undo (v y : X₂) (s : ℝ) :
      u * (s * phaseMean K v (-y) ((1:ℂ) • w) s) = sigma J v y w s := by
    rw [one_smul,rod_period hj.compact hj.convex nz period]
    unfold u sigma
    rw [Complex.exp_neg]
    field_simp
  apply Residues.of_cross ((l.const_mul u).congr' (Eventually.of_forall (undo m c)))
    ((r.const_mul u).congr' (Eventually.of_forall (undo (-m) d)))
  simp only [one_smul] at e
  linear_combination u * e

end Matheron.Boundary.Endpoint
