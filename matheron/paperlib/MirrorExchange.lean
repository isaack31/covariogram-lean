import HexAxis
import MirrorBranch

/-! Reflection across the middle of the hexagon sector. A single
analytic branch and two directional derivatives determine the label
at the other normal, regardless of the intervening crossings. -/
open Set Metric Filter
open scoped Real Topology
noncomputable section
namespace Matheron.DoubleTilt.Turn

private theorem angular_simple {f g : ℂ → ℂ}
    (df : Differentiable ℂ f) (dg : Differentiable ℂ g)
    (zf : f 0 = 0) (zg : g 0 = 0) (two : analyticOrderNatAt (f*g) 0 = 2) :
    deriv f 0 ≠ 0 := by
  have fin : analyticOrderAt (f*g) 0 ≠ ⊤ := by
    intro e
    simp [analyticOrderNatAt,e] at two
  rw [analyticOrderAt_mul (df.analyticAt 0) (dg.analyticAt 0)] at fin
  have nf : analyticOrderAt f 0 ≠ ⊤ := fun e => fin (by simp [e])
  have ng : analyticOrderAt g 0 ≠ ⊤ := fun e => fin (by simp [e])
  have pf : analyticOrderNatAt f 0 ≠ 0 := by
    have h : analyticOrderAt f 0 ≠ 0 := by simp [analyticOrderAt_eq_zero,df.analyticAt 0,zf]
    simp [analyticOrderNatAt,nf,h]
  have pg : analyticOrderNatAt g 0 ≠ 0 := by
    have h : analyticOrderAt g 0 ≠ 0 := by simp [analyticOrderAt_eq_zero,dg.analyticAt 0,zg]
    simp [analyticOrderNatAt,ng,h]
  rw [analyticOrderNatAt_mul (df.analyticAt 0) (dg.analyticAt 0) nf ng] at two
  exact simple_of_count_order df (by omega)

private theorem reflected_distinct {A : ℂ → ℂ → ℂ} {a : ℂ → ℂ}
    (da : Differentiable ℂ (Function.uncurry A)) (aa : AnalyticAt ℂ a 0)
    (mid : a 0 = 0) (angle : deriv (fun b => A b 0) 0 ≠ 0)
    (plus : ∀ᶠ b in 𝓝 (0:ℂ), A b (a b) = 0) :
    ¬ ∀ᶠ b in 𝓝 (0:ℂ), A (-b) (a b) = 0 := by
  intro minus
  let L := fderiv ℂ (Function.uncurry A) (0,0)
  have d := (da (0,0)).hasFDerivAt
  have t := aa.differentiableAt.hasDerivAt
  have up : HasDerivAt (fun b => A b (a b)) (L (1,deriv a 0)) 0 :=
    d.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' (0:ℂ)).prodMk t) (by simp [mid])
  have down : HasDerivAt (fun b => A (-b) (a b)) (L (-1,deriv a 0)) 0 :=
    d.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' (0:ℂ)).neg.prodMk t) (by simp [mid])
  have hor : HasDerivAt (fun b => A b 0) (L (1,0)) 0 :=
    d.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id' (0:ℂ)).prodMk (hasDerivAt_const (0:ℂ) (0:ℂ))) rfl
  have p := up.unique ((hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq plus)
  have q := down.unique ((hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq minus)
  have e : ((1,0) : ℂ × ℂ) + (1,0) = (1,deriv a 0) - (-1,deriv a 0) := by
    ext <;> simp
  have bad : 2 * L (1,0) = 0 := by
    rw [two_mul,← map_add,e,map_sub,p,q,sub_self]
  exact angle (hor.deriv.trans ((mul_eq_zero.mp bad).resolve_left two_ne_zero))

private theorem transmit {S : Set ℂ} (conn : IsPreconnected S)
    (mid : (0:ℂ) ∈ S) (endpt : (-1:ℂ) ∈ S) {f g : ℂ → ℂ}
    (af : AnalyticOnNhd ℂ f S) (ag : AnalyticOnNhd ℂ g S)
    (germ : ∀ᶠ b in 𝓝 (0:ℂ), f b * g b = 0)
    (live : ¬ ∀ᶠ b in 𝓝 (0:ℂ), g b = 0) : f (-1) = 0 := by
  have off := ((ag 0 mid).eventually_eq_zero_or_eventually_ne_zero).resolve_left live
  have zero : ∀ᶠ b in 𝓝[≠] (0:ℂ), f b = 0 := by
    filter_upwards [off,germ.filter_mono nhdsWithin_le_nhds] with b nz eq
    exact (mul_eq_zero.mp eq).resolve_right nz
  exact af.eqOn_zero_of_preconnected_of_frequently_eq_zero conn mid zero.frequently endpt

theorem Mirror.exchange {A B H : ℂ → ℂ → ℂ} {j : ℕ} (h : Mirror H j)
    (da : Differentiable ℂ (Function.uncurry A))
    (db : Differentiable ℂ (Function.uncurry B))
    (mul : ∀ b z, H b z = A b z * B b z)
    (one : count (A (-1)) Real.pi = 1) {z : ℂ}
    (hz : z ∈ ball (0:ℂ) Real.pi) (hit : A (-1) z = 0) :
    (Odd j → A 1 z = 0) ∧ (Even j → B 1 z = 0) := by
  let S := Complex.ofReal '' Icc (-1:ℝ) 1
  have conn : IsPreconnected S :=
    isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
  have endpt : (-1:ℂ) ∈ S := ⟨-1,by norm_num,by simp⟩
  have mid : (0:ℂ) ∈ S := ⟨0,by norm_num,by simp⟩
  have free : ∀ b ∈ S, ∀ w ∈ sphere (0:ℂ) π, A b w ≠ 0 := by
    rintro _ ⟨b,hb,rfl⟩ w hw zero
    exact h.free b hb w hw ((mul _ _).trans (mul_eq_zero_of_left zero _))
  obtain ⟨a,aa,pick⟩ := analytic_single_branch Real.pi_pos conn da free endpt one
  have atLeft : a (-1) = z := ((pick _ endpt).self_of_nhds.2.2.2 _ hz hit).symm
  obtain ⟨inside,zero,simple,_⟩ := (pick 0 mid).self_of_nhds
  have root : H 0 (a 0) = 0 := by rw [mul,zero,zero_mul]
  have pair : AnalyticOnNhd ℂ (fun b => (-b,a b)) S := fun b hb =>
    analyticAt_id.neg.prod (aa b hb)
  have af : AnalyticOnNhd ℂ (fun b => A (-b) (a b)) S := fun b hb =>
    AnalyticAt.comp (f := fun x => (-x,a x)) (x := b) (joint_analytic da _) (pair b hb)
  have ag : AnalyticOnNhd ℂ (fun b => B (-b) (a b)) S := fun b hb =>
    AnalyticAt.comp (f := fun x => (-x,a x)) (x := b) (joint_analytic db _) (pair b hb)
  have plus : ∀ᶠ b in 𝓝 (0:ℂ), A b (a b) = 0 := (pick 0 mid).mono fun _ e => e.2.1
  have germ : ∀ᶠ b in 𝓝 (0:ℂ), A (-b) (a b) * B (-b) (a b) = 0 := by
    filter_upwards [plus] with b eq
    rw [← mul,h.even,mul,eq,zero_mul]
  have slope (w : ℂ) : deriv (H 0) w =
      deriv (A 0) w * B 0 w + A 0 w * deriv (B 0) w := by
    rw [show H 0 = A 0 * B 0 from funext (mul 0)]
    exact (((vertical_slice da 0) w).hasDerivAt.mul ((vertical_slice db 0) w).hasDerivAt).deriv
  constructor
  · intro odd
    have live : ¬ ∀ᶠ b in 𝓝 (0:ℂ), B (-b) (a b) = 0 := by
      intro dead
      have van : B 0 (a 0) = 0 := by simpa only [neg_zero] using dead.self_of_nhds
      apply h.odd odd _ inside root
      rw [slope,zero,van,zero_mul,mul_zero,add_zero]
    simpa only [neg_neg,atLeft] using transmit conn mid endpt af ag germ live
  intro even
  have center := h.middle even _ inside root
  rw [center] at zero simple
  have vanish : B 0 0 = 0 := by
    have e := h.double even
    rw [slope,zero,zero_mul,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left simple
  have ang : deriv (fun b => A b 0) 0 ≠ 0 := by
    have line : Differentiable ℂ (fun b : ℂ => (b,(0:ℂ))) := by fun_prop
    have e : (fun b => H b 0) = (fun b => A b 0) * (fun b => B b 0) :=
      funext fun b => mul b 0
    have ord := h.order even
    rw [e] at ord
    exact angular_simple (da.comp line) (db.comp line) zero vanish ord
  have live := reflected_distinct da (aa 0 mid) center ang plus
  have rev : ∀ᶠ b in 𝓝 (0:ℂ), B (-b) (a b) * A (-b) (a b) = 0 :=
    germ.mono fun _ eq => (mul_comm _ _).trans eq
  simpa only [neg_neg,atLeft] using transmit conn mid endpt ag af rev live

end Matheron.DoubleTilt.Turn
