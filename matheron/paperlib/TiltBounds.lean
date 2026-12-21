import ProjectedExcess

/-! A common scale and a strictly positive lower bound for all the
chosen directions in the nonsplit case. -/
open Set Module
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K P Q : Set E₆} {p : E₆ →ₗ[ℝ] Plane}
  {T : Set ↥(directions P ⊓ directions Q : Submodule ℝ E₆)}

theorem split_or_compact_tilt (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (d : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 2)
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    {c : ℝ} (hc : 0 < c) (lo : ∀ x ∈ P, c ≤ area P T x)
    (ker : LinearMap.ker p = directions Q)
    {U : Set Plane} (compact : IsCompact U) (ne : U.Nonempty) :
    Splits (K-K) ∨ ∃ b > 0, ∀ u ∈ U, ∀ s : ℝ, 2 ≤ s →
      b ≤ s * tiltedMean (p '' P) u (fun y => baseArea P p T y - c) s := by
  have base := projected_body hK sum k v dq ker
  have hi := excess_integrable k kt ker c
  have hf : ∀ x ∈ P, baseArea P p T (p x) - c = area P T x - c :=
    fun x hx => congrArg (fun r => r-c) (baseArea_eq (T := T) ker x hx)
  exact split_or_compact_mean hK sum k v dq d kt vt nt hc lo base hi hf compact ne

theorem split_or_finite_tilt (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (d : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 2)
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    {c : ℝ} (hc : 0 < c) (lo : ∀ x ∈ P, c ≤ area P T x)
    (ker : LinearMap.ker p = directions Q)
    (S : Finset Plane) (ne : S.Nonempty) :
    Splits (K-K) ∨ ∃ b R : ℝ, 0 < b ∧ ∀ s ≥ R, ∀ u ∈ S,
      b ≤ s * tiltedMean (p '' P) u (fun y => baseArea P p T y - c) s := by
  rcases split_or_compact_tilt hK sum k v dq d kt vt nt hc lo ker
    S.finite_toSet.isCompact (show (S : Set Plane).Nonempty from ne) with sp | ⟨b,hb,bd⟩
  · exact .inl sp
  exact .inr ⟨b,2,hb,fun s hs u hu => bd u hu s hs⟩

end Matheron.Boundary
