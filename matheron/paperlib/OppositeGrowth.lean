import GridBranches

/-! Pairing opposite frequencies cancels each section's translation.
This step also applies to a segment and to a point. -/
open Set Filter ConvexBody Matheron.Boundary Matheron.Mean Matheron.Spectrum
open scoped Real RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {A B : Figure} {a b : X} {F G : X → ℂ → ℂ} {m : ℕ → ℕ}

private theorem moved_support (A : Figure) (a w : X) :
    supportValue ((A : Set X)+{a}) 0 w = A.innerSupportFun w + ⟪w,a⟫ := by
  let P : Figure := ⟨{a},convex_singleton _,isCompact_singleton,singleton_nonempty _⟩
  change supportValue ((A + P : Figure) : Set X) 0 w = _
  rw [← support_eq,innerSupportFun_add,support_eq P]
  simp [supportValue,P]

def oppositeLog (F : X → ℂ → ℂ) (w : X) (t : ℝ) :=
  Real.log ‖F w t‖ + Real.log ‖F w (-t)‖

theorem RayFamily.opposite (hf : RayFamily m ((A : Set X) + {a}) F)
    (sym : -(A : Set X) = A) (w : X) :
    Tendsto (fun n => (Scales.grid (m n)).avg (fun t => oppositeLog F w t / t)) atTop
      (𝓝 (2*A.innerSupportFun w)) := by
  have eq : -A = A := SetLike.ext' ((coe_neg A).trans sym)
  have lim := (hf.means w 1).add (hf.means w (-1))
  simp only [rayMean,Complex.ofReal_one,Complex.ofReal_neg,mul_one,mul_neg,one_smul,
    neg_smul,moved_support,inner_neg_left,← innerSupportFun_neg A,eq] at lim
  rw [show 2*A.innerSupportFun w = A.innerSupportFun w + ⟪w,a⟫ +
    (A.innerSupportFun w + -⟪w,a⟫) by ring]
  simpa only [oppositeLog,Complex.ofReal_neg,add_div,Scales.add] using! lim

/-- A sufficient upper estimate. It is required only when the two
directions are separately normalized by the support of the sum. -/
def MixedBound (T : Figure) (F G : X → ℂ → ℂ) :=
  ∀ u v : X, T.innerSupportFun u = 1 → T.innerSupportFun v = 1 →
    ∀ c > (2:ℝ), ∀ᶠ t : ℝ in atTop, oppositeLog F u t + oppositeLog G v t ≤ c*t

theorem mixed_support (hk : StrictMono m)
    (hf : RayFamily m ((A : Set X) + {a}) F) (hg : RayFamily m ((B : Set X) + {b}) G)
    (sa : -(A : Set X) = A) (sb : -(B : Set X) = B) (bound : MixedBound (A+B) F G)
    {u v : X} (hu : (A+B).innerSupportFun u = 1) (hv : (A+B).innerSupportFun v = 1) :
    A.innerSupportFun u + B.innerSupportFun v ≤ 1 := by
  by_contra! h
  obtain ⟨c,pc,lt⟩ := exists_between (show 2 < 2*A.innerSupportFun u + 2*B.innerSupportFun v by linarith)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (bound u v hu hv c pc)
  have esc := Scales.grid_escapes.comp hk
  apply lt.not_ge
  refine le_of_tendsto ((hf.opposite sa u).add (hg.opposite sb v)) ?_
  filter_upwards [esc R] with n hn
  let s := Scales.grid (m n)
  change s.avg _ + s.avg _ ≤ c
  rw [← Scales.add,← s.const c]
  apply s.mono
  intro i hi
  rw [← add_div,div_le_iff₀ (s.pos i)]
  exact hR _ (hn i hi)

end Matheron.DoubleTilt
