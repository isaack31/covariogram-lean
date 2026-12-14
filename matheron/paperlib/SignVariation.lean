import MixedPlane
import Reassignment

open Set Metric MeasureTheory Module ConvexBody
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Mean
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆}

/-- Odd first variations disappear if the test is even on both
orthogonal complements. This depends on the selected summands. -/
def Balanced (K P Q : Set E₆) : Prop :=
  ∀ F : ConvexBody E₆,
    (∀ u ∈ ((directions P)ᗮ : Set E₆) ∪ ((directions Q)ᗮ : Set E₆),
      F.innerSupportFun u = F.innerSupportFun (-u)) →
    HasDerivWithinAt (fun t : ℝ => volume.real (K + t • (F : Set E₆)) -
      volume.real (K + t • (-(F : Set E₆)))) 0 (Ici 0) 0

def supportTest {n : ℕ} (F : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    C(EuclideanSpace ℝ (Fin n),ℝ) := ⟨F.innerSupportFun,support_continuous F⟩

section
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)

/-- First variation for a compact convex set, in ambient coordinates. -/
theorem firstVariation (hn : 1 ≤ n) (A F : ConvexBody V) :
    HasDerivWithinAt (fun t : ℝ => volume.real ((A : Set V) + t • (F : Set V)))
      (areaTest (Surface.surface A) (supportTest F)) (Ici 0) 0 := by
  have v := hasDerivWithinAt_volume_real_add_smul hn A F
  have m : (mixedVolume fun r : Fin n => if r.val < n - 1 then A else F) =
      mixedQuermassintegral 0 A F := by
    rw [mixedQuermassintegral_def]
    congr 1
    funext r
    split_ifs <;> first | rfl | omega
  have e := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure hn le_rfl A F
  rw [Nat.sub_self] at e
  have pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [m,e,← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul] at v
  rw [Surface.areaTest_surface]
  have c (t : ℝ) (ht : 0 ≤ t) :
      volume.real ((A : Set V) + t • (F : Set V)) = volume.real ((A + max t 0 • F : ConvexBody V) : Set V) := by
    rw [max_eq_left ht,coe_add,coe_smul]
  exact v.congr c (c 0 le_rfl)

end

private theorem parity (hK : Body K) {ν : Measure E₆} [IsFiniteMeasure ν] {τ : C(E₆,ℝ)}
    (comp : Comparison (Surface.surface (Surface.body hK)) ν τ)
    (level : ∀ u, ‖u‖ = 1 → τ u ^ 2 = 1 →
      u ∈ ((directions P)ᗮ : Set E₆) ∪ ((directions Q)ᗮ : Set E₆)) : Balanced K P Q := by
  intro F hF
  have odd : Antisymmetric (supportTest F - supportTest (-F)) := by
    intro x
    simp [supportTest,innerSupportFun_neg]
  have zero : areaTest (Surface.surface (Surface.body hK)) (supportTest F - supportTest (-F)) = 0 := by
    rw [comp.localize odd]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with u hu
    split_ifs with h
    · exact sub_eq_zero.mpr ((hF u (level u (by simpa [mem_sphere] using hu) h)).trans
        (innerSupportFun_neg F u).symm)
    · rfl
  have var := firstVariation (by decide : 1 ≤ 6) (Surface.body hK)
  have d := (var F).sub (var (-F))
  rw [← map_sub,zero,coe_neg] at d
  exact d

/-- The selected summands carry both the geometric and the variation
information before any assumption on their ranks or product structure. -/
theorem balanced_split (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L) :
    ∃ P Q, AmbiguousSplit K L P Q ∧
      ¬ HasCentre ((directions Q).mkQ '' K) ∧ ¬ HasCentre ((directions P).mkQ '' K) ∧
      Balanced K P Q ∧ Balanced L P Q := by
  obtain ⟨a,b,ha,hb,r⟩ := Surface.sublinear_rates (by decide) hK hL eq
  have ev := Surface.evenTests_of_covariogram hK hL eq
  obtain ⟨U,T,cross,sum,diff,l,s⟩ := r.split ev ha hb
    (Surface.strictTests (by decide) hK hL (by simpa using congrFun eq 0) bad)
  obtain ⟨h,na,nb⟩ := ranked_of_contacts hK bad cross sum diff l s
  obtain ⟨τ,comp,id⟩ := r.comparison ev ha hb
  have level (u : E₆) (hu : ‖u‖ = 1) (ht : τ u ^ 2 = 1) :
      u ∈ ((directions (summand a))ᗮ : Set E₆) ∪ ((directions (summand b))ᗮ : Set E₆) := by
    have d := id u hu
    rcases sq_eq_one_iff.mp ht with t | t
    · rw [t] at d
      have z : b u + b (-u) = 0 := by linarith
      exact Or.inr (orthogonal_of_constant fun _ hx _ hy =>
        (summand_constant z hx).trans (summand_constant z hy).symm)
    · rw [t] at d
      have z : a u + a (-u) = 0 := by linarith
      exact Or.inl (orthogonal_of_constant fun _ hx _ hy =>
        (summand_constant z hx).trans (summand_constant z hy).symm)
  exact ⟨_,_,h,na,nb,parity hK comp level,parity hL
    (ν := Surface.surface (Surface.body hK)) (τ := τ)
    ⟨comp.even,comp.bound,comp.backward,comp.forward⟩ level⟩

/-- Preserve the variation information when passing from the two
factorization rates to the exceptional rank configuration. -/
theorem balanced_frontier (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (failure : ¬ ProductPair K L) :
    ∃ P Q, PlaneOverlap K L P Q ∧ Balanced K P Q ∧ Balanced L P Q := by
  obtain ⟨P,Q,h,na,nb,k,l⟩ := balanced_split hK hL eq bad
  refine ⟨P,Q,?_,k,l⟩
  have p := h.rankP
  have q := h.rankQ
  have rank := h.rank
  rw [finrank_euclideanSpace_fin] at p q rank
  have large := mt (direct_of_ranks hK hL eq bad h.sum h.diff h.left.1 h.left.2.1
    h.right.1 h.right.2.1 (by omega) (by omega)) (fun d => failure (d.productPair hK bad))
  have ca (f : FixedSections P (directions Q)) :=
    failure ((Direct.of_fixedSections hK h.sum h.diff h.left.2.1 f).productPair hK bad)
  have cb (f : FixedSections Q (directions P)) :=
    failure ((Direct.of_fixedSections_right hK h.sum h.diff h.right.2.1 f).productPair hK bad)
  exact ⟨h,by omega,by omega,by omega,na,nb,ca,cb,
    fun f => ca (f.fixed h.left.1 h.left.2.1),fun f => cb (f.fixed h.right.1 h.right.2.1)⟩

end Matheron.Mean
