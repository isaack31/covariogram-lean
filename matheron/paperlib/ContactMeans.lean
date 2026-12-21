import ContactCeiling
import MeanSqueeze

/-! Identification of the two individual growth rates at a pair of
contacts. Sections are kept in the original coordinates. -/
open Set MeasureTheory Filter Polynomial Matheron.Contact Matheron.Liu
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {K L A B : Set E} {a b : BaseContact K} {P Q : ℂ → ℂ[X]}
    {f g : V → ℂ} {p q v x y : E} {d l : ℕ} {k : ℕ → ℕ} {r s : C(E,ℝ)}

/-- Support of the section of A through x parallel to the directions
of B, measured from p. By section_coset this is an affine translate of
the corresponding section in the common plane. -/
def sectionHeight (A B : Set E) (x p v : E) :=
  supportValue {z | z ∈ A ∧ z-x ∈ directions B} p v

private theorem peak_section (ka : IsCompact A) (hx : x ∈ A) (B : Set E) (p v : E) :
    ∃ z ∈ A, z-x ∈ directions B ∧ sectionHeight A B x p v = ⟪v,z-p⟫ ∧
      ∀ w ∈ A, w-x ∈ directions B → ⟪v,w-p⟫ ≤ ⟪v,z-p⟫ := by
  let S := {z | z ∈ A ∧ z-x ∈ directions B}
  have cs : IsCompact S := ka.inter_right
    ((directions B).isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const))
  have mem : x ∈ S := ⟨hx,by rw [sub_self]; exact Submodule.zero_mem _⟩
  obtain ⟨z,hz,eq,hi⟩ := cs.exists_sSup_image_eq_and_ge ⟨x,mem⟩
    (show Continuous (fun z => ⟪v,z-p⟫) by fun_prop).continuousOn
  exact ⟨z,hz.1,hz.2,eq,fun w hw h => hi w ⟨hw,h⟩⟩

private theorem same_section (ker : ∀ z, (a.frame z).1 = 0 ↔ z ∈ directions B)
    (hy : y ∈ B) {w : E} (hw : w ∈ B) (loc : a.x = (a.frame (x+y)).1) (u : E) :
    (a.frame (u+w)).1 = a.x ↔ u-x ∈ directions B := by
  have h : (a.frame w).1 = (a.frame y).1 := by
    rw [← sub_eq_zero,← Prod.fst_sub,← map_sub,ker]
    exact Submodule.subset_span ⟨w,hw,y,hy,rfl⟩
  rw [loc,map_add,map_add,Prod.fst_add,Prod.fst_add,h,add_left_inj,← sub_eq_zero,
    ← Prod.fst_sub,← map_sub,ker]

private theorem section_lower (hK : Body K) (sum : K = A+B)
    (ka : IsCompact A) (hx : x ∈ A) (hy : y ∈ B)
    (ker : ∀ z, (a.frame z).1 = 0 ↔ z ∈ directions B) (loc : a.x = (a.frame (x+y)).1)
    (row : TiltRow K f g p q b.axis a.axis d l (Liu.axis v) (fibreRatio K a.frame a.x) P)
    (nz : (P 0).coeff d ≠ 0) (hk : StrictMono k) (growth : AxisGrowth g k s)
    (ag : Along (recentered g q) a.axis l) (sh : ShiftBound g) (peak : ∃ w ∈ B, ⟪v,w⟫ = s v) :
    lowerMean k (fun t => (P t).coeff d) (sectionHeight A B x p v) := by
  obtain ⟨z,hz,hzx,val,_⟩ := peak_section ka hx B p v
  obtain ⟨w,hw,eq⟩ := peak
  have mem : z+w ∈ K := by rw [sum]; exact ⟨z,hz,w,hw,rfl⟩
  have lo := fibre_mean_lower row hK a.pos (baseAxis_real b.frame b.dir) nz hk growth ag
    (baseAxis_real a.frame a.dir) sh mem ((same_section ker hy hw loc z).mpr hzx)
  rw [inner_add_right,eq,show ⟪v,z⟫ + s v - ⟪v,p⟫ - s v = ⟪v,z-p⟫ by
    rw [inner_sub_right]; ring] at lo
  rwa [val]

/-- At every contact pair the leading coefficients separately recover
the section supports. The sequence k is fixed before the choice of v.
Only the values at zero are required to attain the specified degrees. -/
theorem contact_means (hK : Body K) (hL : Body L) (fac : Factorization K L f g)
    (sum : K = summand r + summand s) (rates : ∀ u, hK.support 0 u = r u + s u)
    (ka : IsCompact (summand r)) (kb : IsCompact (summand s))
    (hk : StrictMono k) (gf : AxisGrowth f k r) (gg : AxisGrowth g k s)
    (hx : x ∈ summand r) (hy : y ∈ summand s)
    (pa : ∀ z, (a.frame z).1 = 0 ↔ z ∈ directions (summand s))
    (pb : ∀ z, (b.frame z).1 = 0 ↔ z ∈ directions (summand r))
    (la : a.x = (a.frame (x+y)).1) (lb : b.x = (b.frame (x+y)).1)
    (af : Along (recentered f p) b.axis d) (ag : Along (recentered g q) a.axis l)
    (row : TiltRow K f g p q b.axis a.axis d l (Liu.axis v) (fibreRatio K a.frame a.x) P)
    (other : TiltRow K g f q p a.axis b.axis l d (Liu.axis v) (fibreRatio K b.frame b.x) Q)
    (nz : (P 0).coeff d ≠ 0) (ne : (Q 0).coeff l ≠ 0) :
    Tendsto (rayMean k (fun t => (P t).coeff d)) atTop (𝓝 (sectionHeight (summand r) (summand s) x p v)) ∧
    Tendsto (rayMean k (fun t => (Q t).coeff l)) atTop (𝓝 (sectionHeight (summand s) (summand r) y q v)) := by
  have rev := sum.trans (add_comm _ _)
  have lb' : b.x = (b.frame (y+x)).1 := by rw [add_comm y]; exact lb
  obtain ⟨sf,sg⟩ := fac.shift_bounds hK hL
  have lo := section_lower hK sum ka hx hy pa la row nz hk gg ag sg
    (summand_attains hK rev rates v)
  have hi := section_lower hK rev kb hy hx pb lb' other ne hk gf af sf
    (summand_attains hK sum (fun u => (rates u).trans (add_comm _ _)) v)
  refine lowerMean.paired (D := ‖(P 0).coeff d‖ * ‖(Q 0).coeff l‖) hk lo hi ?_
  intro c hc t ht
  have ceil : ∀ z ∈ K, (a.frame z).1 = a.x → (b.frame z).1 = b.x → ⟪v,z⟫ < c + ⟪v,p+q⟫ := by
    intro z hz ha hb
    rw [sum] at hz
    obtain ⟨u,hu,w,hw,rfl⟩ := hz
    obtain ⟨_,_,_,ea,ma⟩ := peak_section ka hx (summand s) p v
    obtain ⟨_,_,_,eb,mb⟩ := peak_section kb hy (summand r) q v
    have lu := ma u hu ((same_section pa hy hw la u).mp ha)
    dsimp only at hb ⊢
    rw [add_comm u w] at hb
    have lw := mb w hw ((same_section pb hx hu lb' w).mp hb)
    rw [← ea,inner_sub_right] at lu
    rw [← eb,inner_sub_right] at lw
    rw [inner_add_right,inner_add_right]
    linarith only [hc,lu,lw]
  simpa only [add_sub_cancel_right] using contact_ceiling hK row other ag ceil ht

end Matheron.Boundary
