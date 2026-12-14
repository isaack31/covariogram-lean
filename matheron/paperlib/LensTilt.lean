import LensSymmetry

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D S : Set Base} {r : Base → ℝ}

variable {o : Base}

def massAt (D : Set Base) (o : Base) (l : RealTest) (s : ℝ) :=
  ∫ x in D, Real.exp (s*l (x-o))

private theorem massAt_factor (D : Set Base) (o : Base) (l : RealTest) (s : ℝ) (u : Base → ℝ) :
    (∫ x in D, Real.exp (s*l (x-o))*u x) =
      Real.exp (-(s*l o)) * ∫ x in D, Real.exp ((s • l) x)*u x := by
  rw [← integral_const_mul]
  have id (x) : s*l (x-o) = -(s*l o) + (s • l) x := by
    rw [map_sub,smul_apply,smul_eq_mul]; ring
  simp_rw [id,Real.exp_add,mul_assoc]

theorem massAt_eq (D : Set Base) (o : Base) (l : RealTest) (s : ℝ) :
    massAt D o l s = Real.exp (-(s*l o)) * ∫ x in D, Real.exp ((s • l) x) := by
  simpa [massAt] using massAt_factor D o l s (fun _ => 1)

theorem massAt_pos (k : IsCompact D) (full : (interior D).Nonempty) (o : Base) (l : RealTest) (s : ℝ) :
    0 < massAt D o l s := by
  rw [massAt_eq]
  exact mul_pos (Real.exp_pos _) (weight_pos k full _)

theorem massAt_continuous (k : IsCompact D) (o : Base) (l : RealTest) :
    Continuous (massAt D o l) := by
  have a : Continuous (horizontal D (fun _ => 1)) :=
    continuousOn_univ.mp (entire_horizontal (g := fun _ => 1) k
      (integrableOn_const k.measure_lt_top.ne)).continuousOn
  have c : Continuous (fun t : ℝ => Complex.ofRealCLM.comp (t • l)) := by fun_prop
  have eq (s : ℝ) : massAt D o l s =
      Real.exp (-(s*l o)) * (horizontal D (fun _ => 1) (Complex.ofRealCLM.comp (s • l))).re := by
    rw [massAt_eq]
    have p : horizontal D (fun _ => 1) (Complex.ofRealCLM.comp (s • l)) =
        ↑(∫ x in D, Real.exp ((s • l) x)) := by
      simp [horizontal,← integral_complex_ofReal,Complex.ofReal_exp]
    rw [p,Complex.ofReal_re]
  simp_rw [funext eq]
  exact Continuous.mul (by fun_prop) (Complex.continuous_re.comp (a.comp c))

/-- The imbalance at s is orthogonal to the profile minus any constant. -/
theorem FirstRatio.orthogonal (h : FirstRatio D r) (k : IsCompact D) (full : (interior D).Nonempty)
    (c : ContinuousOn r D) (o : Base) (l : RealTest) (s m : ℝ) :
    (∫ x in D, (r x-m)*((massAt D o l s / massAt D o l (-s)) * Real.exp ((-s)*l (x-o))
      - Real.exp (s*l (x-o)))) = 0 := by
  let Z := massAt D o l
  let g (t : ℝ) (x : Base) := Real.exp (t*l (x-o))
  let V (t : ℝ) := ∫ x in D, g t x*r x
  have d (t : ℝ) : V t / Z t = ratio D r 1 (t • l) := by
    unfold V g Z ratio
    rw [massAt_factor,massAt_eq,mul_div_mul_left _ _ (Real.exp_pos _).ne']
    simp
  have same : V s / Z s = V (-s) / Z (-s) := by
    rw [d,d,show (-s) • l = -(s • l) from neg_smul s l]
    exact h _
  have p := (massAt_pos k full o l s).ne'
  have n := (massAt_pos k full o l (-s)).ne'
  have e : V s * Z (-s) = V (-s) * Z s := (div_eq_div_iff p n).mp same
  have cg (t) : ContinuousOn (g t) D := by unfold g;fun_prop
  have ig (t) : IntegrableOn (fun x => (r x-m)*g t x) D :=
    ((c.sub continuousOn_const).mul (cg t)).integrableOn_compact k
  have id (t) : (∫ x in D, (r x-m)*g t x) = V t - m*Z t := by
    simp_rw [sub_mul,mul_comm (r _) (g t _)]
    have iv : IntegrableOn (fun x => g t x * r x) D := ((cg t).mul c).integrableOn_compact k
    rw [integral_sub iv (((cg t).integrableOn_compact k).const_mul m),integral_const_mul]
    rfl
  have expand (x) : (r x-m)*(Z s / Z (-s)*g (-s) x - g s x) =
      Z s / Z (-s)*((r x-m)*g (-s) x) - (r x-m)*g s x := by ring
  change (∫ x in D, (r x-m)*(Z s / Z (-s)*g (-s) x - g s x)) = 0
  simp_rw [expand]
  rw [integral_sub ((ig (-s)).const_mul _) (ig s),integral_const_mul,id,id]
  have nz : Z (-s) ≠ 0 := n
  field_simp
  linear_combination -e

end Matheron.Fibre.Modes.Horizontal
