import RegularRays
import RadialBodies
import BandProducts

/-! At a simple Fourier zero, the vanishing factor is unique.
Connectedness of the punctured plane makes the choice independent
of the direction on each analytic branch. -/
open Set MeasureTheory Filter Matheron.Boundary Matheron.Liu Matheron.Mean Matheron.Spectrum
open scoped Real RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "U" => ({0}ᶜ : Set X)
variable {A B : Set X} {F G : X → ℂ → ℂ} {m : ℕ → ℕ} {T : Figure}

/-- An arbitrary translate contributes a nowhere vanishing factor. -/
theorem remove_offset {x : X} (body : Body (T : Set X)) (sum : A+B = (T : Set X) + {x})
    (f : RayFamily m A F) (g : RayFamily m B G)
    (prod : ∀ w z, F w z * G w z / (F w 0 * G w 0) = Liu.ray (A+B) (axis w) z) (w : X) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z, H z ≠ 0) ∧
      ∀ z, exponentialTransform (T : Set X) (z • axis w) = F w z * G w z * H z := by
  have full : Body (A+B) := by rw [sum]; exact SignedCaps.shifted body _
  have nz := Complex.ofReal_ne_zero.mpr (vol_pos full).ne'
  let c := (volume.real (A+B):ℂ) / (F w 0 * G w 0)
  refine ⟨fun z => c * Complex.exp (-(z * axis w x)),by fun_prop,
    fun z => mul_ne_zero (div_ne_zero nz (mul_ne_zero (f.origin w) (g.origin w)))
      (Complex.exp_ne_zero _),fun z => ?_⟩
  have back : (fun y => y-x) '' (A+B) = (T : Set X) := by
    rw [sum,add_singleton,image_image]
    simp
  have tr := Fibre.translate_laplace full.compact (z • axis w) x
  rw [back] at tr
  change exponentialTransform (T : Set X) (z • axis w) =
    Complex.exp (-(z * axis w x)) * exponentialTransform (A+B) (z • axis w) at tr
  have eq := prod w z
  rw [Liu.ray,← div_eq_inv_mul,eq_div_iff nz] at eq
  rw [tr,← eq]
  unfold c
  ring

/-- A nonzero real derivative along the Fourier line makes the
vanishing factor simple and the complementary factor nonzero. -/
theorem simple_factor {f g : ℂ → ℂ} {t : ℝ} {Z : ℝ → ℂ}
    (af : Differentiable ℂ f) (ag : Differentiable ℂ g)
    (eq : ∀ y, Z y = f (imaginary y) * g (imaginary y))
    (root : f (imaginary t) = 0) (der : deriv (fun y => (Z y).re) t ≠ 0) :
    g (imaginary t) ≠ 0 ∧ mult f (imaginary t) = 1 := by
  let J (z : ℂ) := Complex.I * ((π:ℂ)*z)
  have dj : Differentiable ℂ J := by unfold J; fun_prop
  have hJ (r : ℝ) : J r = imaginary r := by simp [J,imaginary]
  have d := (((af.comp dj) (t:ℂ)).hasDerivAt.mul ((ag.comp dj) (t:ℂ)).hasDerivAt).real_of_complex.deriv
  simp only [Pi.mul_apply,Function.comp_apply,hJ,root,zero_mul,add_zero] at d
  simp_rw [eq] at der
  have nz : deriv (f ∘ J) (t:ℂ) * g (imaginary t) ≠ 0 := by
    intro bad
    apply der
    rw [bad,Complex.zero_re] at d
    exact d
  refine ⟨right_ne_zero_of_mul nz,?_⟩
  have df := left_ne_zero_of_mul nz
  rw [deriv_comp (t:ℂ) (af (J t)) (dj _),hJ] at df
  rw [entire_mult af,(af.analyticAt _).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    root (left_ne_zero_of_mul df)]
  rfl

/-- Retain the multiplicity when assigning the zero. -/
structure SimpleAt (f g : ℂ → ℂ) (z : ℂ) : Prop where
  root : f z = 0
  other : g z ≠ 0
  order : mult f z = 1

private theorem const_choice {L : RadialLaw T} {n : ℕ}
    (f : RayFamily m A F) (g : RayFamily m B G)
    (one : ∀ w ∈ U, let z := imaginary (L.r n w)
      SimpleAt (F w) (G w) z ∨ SimpleAt (G w) (F w) z) :
    (∀ w ∈ U, SimpleAt (F w) (G w) (imaginary (L.r n w))) ∨
    (∀ w ∈ U, SimpleAt (G w) (F w) (imaginary (L.r n w))) := by
  let S (H : X → ℂ → ℂ) := {w | w ∈ U ∧ H w (imaginary (L.r n w)) ≠ 0}
  have op (H : X → ℂ → ℂ) (cont : Continuous (Function.uncurry H)) : IsOpen (S H) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro w ⟨hw,nz⟩
    have c := (L.analytic n w hw).continuousAt
    have cc : ContinuousAt (fun v => (v,imaginary (L.r n v))) w :=
      continuousAt_id.prodMk ((show Continuous imaginary by unfold imaginary; fun_prop).continuousAt.comp c)
    exact inter_mem (isOpen_compl_singleton.mem_nhds hw) ((cont.continuousAt.comp cc).eventually_ne nz)
  have cv : U ⊆ S F ∪ S G := by
    intro w hw
    rcases one w hw with h|h
    · exact Or.inr ⟨hw,h.other⟩
    exact Or.inl ⟨hw,h.other⟩
  have dis : Disjoint (S F) (S G) := by
    apply Set.disjoint_left.mpr
    intro w hf hg
    rcases one w hf.1 with h|h
    · exact hf.2 h.root
    exact hg.2 h.root
  rcases punctured_connected.isPreconnected.subset_or_subset
      (op _ f.joint) (op _ g.joint) dis cv with hf|hg
  · exact Or.inr fun w hw => (one w hw).resolve_left fun h => (hf hw).2 h.root
  exact Or.inl fun w hw => (one w hw).resolve_right fun h => (hg hw).2 h.root

/-- Each positive branch belongs to exactly one factor on the
whole punctured plane. Negative frequencies follow by reversing w. -/
def Assigned (L : RadialLaw T) (F G : X → ℂ → ℂ) :=
  ∀ n : ℕ, (∀ w ∈ U, SimpleAt (F w) (G w) (imaginary (L.r n w))) ∨
    (∀ w ∈ U, SimpleAt (G w) (F w) (imaginary (L.r n w)))

theorem assign_branches {x : X} (bad : Nonpolygon T) (sum : A+B = (T : Set X) + {x})
    (f : RayFamily m A F) (g : RayFamily m B G)
    (prod : ∀ w z, F w z * G w z / (F w 0 * G w 0) = Liu.ray (A+B) (axis w) z) :
    ∃ L : RadialLaw T, Assigned L F G ∧ ∀ n w, w ≠ 0 →
      BandRoot (fun t => Fibre.laplace (T : Set X) (Spectrum.frequency w t))
        (T.innerSupportFun w) n (L.r n w) := by
  obtain ⟨L,br⟩ := strict_law bad.body bad.sym bad.infinite
  refine ⟨L,fun n => const_choice f g (L := L) (n := n) ?_,br⟩
  intro w hw
  obtain ⟨H,dH,nH,eq⟩ := remove_offset bad.body sum f g prod w
  have pos : 0 < L.r n w := pos_of_mul_pos_left
    (lt_trans (by positivity) (br n w hw).1.1) (L.pos _ hw).le
  let Z (t : ℝ) := Fibre.laplace (T : Set X) (Spectrum.frequency w t)
  have root : Z (L.r n w) = 0 := (L.roots w hw _ pos).mpr ⟨n,rfl⟩
  have hit := (mul_eq_zero.mp ((eq (imaginary (L.r n w))).symm.trans root)).resolve_right (nH _)
  have de := (br n w hw).2.2.1
  rcases mul_eq_zero.mp hit with hf|hg
  · obtain ⟨nz,ord⟩ := simple_factor (Z := Z) (f.entire w) ((g.entire w).mul dH)
      (fun t => (eq (imaginary t)).trans (mul_assoc _ _ _)) hf de
    exact Or.inl ⟨hf,left_ne_zero_of_mul nz,ord⟩
  obtain ⟨nz,ord⟩ := simple_factor (Z := Z) (g.entire w) ((f.entire w).mul dH)
    (fun t => (eq (imaginary t)).trans (by rw [mul_comm (F w _),mul_assoc]; rfl)) hg de
  exact Or.inr ⟨hg,left_ne_zero_of_mul nz,ord⟩

end Matheron.DoubleTilt
