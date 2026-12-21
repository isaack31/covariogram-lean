import TiltZeros
import CommonLeading

/-! Common leading forms from real tilts. The degree is chosen from the
actual jets and the vertical direction is restored by continuation. -/
open Set Filter Polynomial
open scoped Topology
noncomputable section
namespace Matheron.Liu

local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {f : V → ℂ} {H : Set V} {K : Set E}

theorem FiniteType.jet (ht : FiniteType f) (an : AnalyticOnNhd ℂ f univ)
    (k : ℕ) (i : V) : FiniteType (lineJet f k i) := by
  obtain ⟨A,R,ha,hr,bound⟩ := ht
  refine ⟨(k.factorial:ℝ)*A*Real.exp (R*‖i‖),R,by positivity,hr,fun v => ?_⟩
  have dg : Differentiable ℂ f := fun x => (an x (mem_univ _)).differentiableAt
  have ent : Differentiable ℂ (fun t : ℂ => f (v + t • i)) :=
    dg.comp (by fun_prop : Differentiable ℂ (fun t : ℂ => v + t • i))
  have le := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := 0) (C := A * Real.exp (R*(‖v‖+‖i‖))) k (show (0:ℝ)<1 by norm_num)
    ent.diffContOnCl (fun z hz => by
      rw [Metric.mem_sphere,dist_zero_right] at hz
      exact (bound _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by simpa only [norm_smul,hz,one_mul] using norm_add_le v (z • i)) hr)) ha))
  refine le.trans (le_of_eq ?_)
  rw [one_pow,div_one,mul_add,Real.exp_add]
  ring

/-- An affine chart and its missing direction. -/
structure SlopeChart (H : Set V) where
  a : V
  b : V
  slope : ∀ x : ℂ, a + x • b ∈ H
  vertical : ∀ t : ℂ, t • b ∈ H
  span : ∀ i ∈ H, ∃ s t : ℂ, i = s • a + t • b

def SlopeChart.dir (L : SlopeChart H) (x : ℂ) := L.a + x • L.b

/-- The only information about the tilted products needed here is that
their pointwise decay sets fit inside a single countable set on each line. -/
def CommonTilts (K : Set E) (H : Set V) : Prop :=
  ∃ L : SlopeChart H, ∀ u : V, ∃ S W : Set ℂ, ¬ S.Countable ∧ W.Countable ∧
    ∀ x ∈ S, (∃ y, L.dir x = axis y) ∧
      ∀ w, Tendsto (fun t => tiltTrace K (L.dir x) u t w) atTop (𝓝 0) → w ∈ W

def SeparatedTop (f : V → ℂ) (H : Set V) : Prop :=
  ∃ (d : ℕ) (Q : V → ℂ), FiniteType Q ∧ AnalyticOnNhd ℂ Q univ ∧ Q 0 = 1 ∧
    (∃ i ∈ H, lineJet f d i 0 ≠ 0) ∧
    (∀ i ∈ H, ∀ v, Q (v + i) = Q v) ∧
    ∀ i ∈ H, Along f i d ∧ ∀ v, lineJet f d i v = lineJet f d i 0 * Q v

theorem Along.polynomial {i : V} {d : ℕ} (e : Along f i d) (v : V) :
    ∃ p : ℂ[X], p.natDegree ≤ d ∧ ∀ t : ℂ, f (v + t • i) = p.eval t := by
  refine ⟨∑ j ∈ Finset.range (d+1),
    C ((j.factorial : ℂ)⁻¹ * lineJet f j i v) * X^j,?_,fun t => ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le j).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  · rw [e,eval_finsetSum]
    simp only [eval_C_mul,eval_pow,eval_X]

theorem Along.invariant {i : V} {d : ℕ} (e : Along f i d) (v : V) (t : ℂ) :
    lineJet f d i (v + t • i) = lineJet f d i v := by
  obtain ⟨p,hp,ep⟩ := e.polynomial v
  have shift : (fun s : ℂ => f (v + t • i + s • i)) = fun s => p.eval (t+s) := by
    funext s
    have plus : t • i + s • i = (t+s) • i := by ext1 x; exact (add_mul _ _ _).symm
    rw [add_assoc,plus,ep]
  have deg : (derivative^[d] p).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((natDegree_iterate_derivative p d).trans (Nat.sub_eq_zero_of_le hp).le)
  unfold lineJet
  rw [shift,funext ep,iteratedDeriv_comp_const_add d (fun x => p.eval x) t,
    polynomial_jet,eq_C_of_natDegree_eq_zero deg]
  simp

theorem SlopeChart.jet_polynomials (L : SlopeChart H)
    (uni : UniformExpansion f H) (k : ℕ) :
    ∃ D : ℕ, ∀ v, ∃ p : ℂ[X], p.natDegree ≤ D ∧
      ∀ x, p.eval x = lineJet f k (L.dir x) v := by
  classical
  obtain ⟨D,e⟩ := uni
  have pol (i : V) (hi : i ∈ H) := Along.polynomial (show Along f i D from e i hi)
  obtain ⟨s,_,card⟩ := (Set.infinite_univ : (Set.univ : Set ℂ).Infinite).exists_subset_card_eq (D+1)
  refine ⟨D,fun v => ?_⟩
  choose q dq eq using fun t : ℂ => pol (t • L.b) (L.vertical t) (v+t • L.a)
  let B (j : ℂ) := Lagrange.basis s id j
  refine ⟨∑ j ∈ s, C ((derivative^[k] (B j)).eval 0) * q j,
    natDegree_sum_le_of_forall_le s _ (fun j _ => (natDegree_C_mul_le _ _).trans (dq j)),fun x => ?_⟩
  obtain ⟨p,dp,ep⟩ := pol (L.dir x) (L.slope x) v
  have small : p.natDegree < s.card := card.symm ▸ Nat.lt_succ_of_le dp
  have inj : Set.InjOn (id : ℂ → ℂ) ↑s := Function.injective_id.injOn
  have interp (m : ℕ) : derivative^[m] p = ∑ j ∈ s, C (p.eval j) * derivative^[m] (B j) := by
    induction m with
    | zero =>
      simpa only [Function.iterate_zero_apply,B,Lagrange.interpolate_apply,id] using
        (Lagrange.eq_interpolate inj (show p.degree < (s.card : WithBot ℕ) from
          degree_le_natDegree.trans_lt (by exact_mod_cast small)))
    | succ m ih =>
      rw [Function.iterate_succ_apply',ih,map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [derivative_C_mul,Function.iterate_succ_apply']
  unfold lineJet
  rw [funext ep,polynomial_jet,interp k]
  simp only [eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_C_mul,eval_C_mul,← eq j x,← ep j,SlopeChart.dir,smul_add,← add_assoc,
    smul_smul,smul_smul,mul_comm x j,mul_comm]

theorem SlopeChart.extend (L : SlopeChart H) (an : AnalyticOnNhd ℂ f univ)
    {k : ℕ} {u v : V} {c : ℂ}
    (h : ∀ x, lineJet f k (L.dir x) u = lineJet f k (L.dir x) v * c) :
    ∀ i ∈ H, lineJet f k i u = lineJet f k i v * c := by
  intro i hi
  obtain ⟨s,t,rfl⟩ := L.span i hi
  let A (w : V) (z : ℂ) := lineJet f k (z • L.a + t • L.b) w
  have ent (w : V) : AnalyticOnNhd ℂ (A w) univ := by
    intro z _
    exact ((analytic_direction_jet an k w) _ (mem_univ _)).comp
      (show AnalyticAt ℂ (fun z : ℂ => z • L.a + t • L.b) z from
        (analyticAt_id.smul analyticAt_const).add analyticAt_const)
  have rhs : AnalyticOnNhd ℂ (fun z => A v z * c) univ :=
    fun z hz => (ent v z hz).mul analyticAt_const
  have ev : ∀ᶠ z : ℂ in 𝓝[≠] 0, A u z = A v z * c := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have eq : z • L.a + t • L.b = z • L.dir (t/z) := by
      rw [SlopeChart.dir,smul_add,smul_smul,mul_div_cancel₀ _ (show z ≠ 0 from hz)]
    unfold A
    rw [eq,lineJet_smul an,lineJet_smul an,h,mul_assoc]
  exact congrFun ((ent u).eq_of_frequently_eq rhs ev.frequently) s

/-- Drop all padding in a uniform expansion. -/
theorem effective_degree (uni : UniformExpansion f H) (unit : f 0 ≠ 0) (ne : H.Nonempty) :
    ∃ d : ℕ, (∀ i ∈ H, Along f i d) ∧ ∃ i ∈ H, ∃ v, lineJet f d i v ≠ 0 := by
  classical
  obtain ⟨D,hd⟩ := uni
  let T := (Finset.range (D+1)).filter (fun k => ∃ i ∈ H, ∃ v, lineJet f k i v ≠ 0)
  obtain ⟨m,hm⟩ := ne
  have mem : T.Nonempty := by
    refine ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),m,hm,0,?_⟩⟩
    have zero : (0:ℂ) • m = 0 := by ext1 x; exact zero_mul _
    simpa [lineJet,zero] using unit
  let d := T.max' mem
  obtain ⟨inside,nz⟩ := Finset.mem_filter.mp (T.max'_mem mem)
  have dd : d ≤ D := Nat.le_of_lt_succ (Finset.mem_range.mp inside)
  refine ⟨d,fun i hi v t => (hd i hi v t).trans ?_,nz⟩
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ dd))
  intro k hk outside
  have z : lineJet f k i v = 0 := by
    by_contra bad
    exact outside (Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.le_max' T k (Finset.mem_filter.mpr ⟨hk,i,hi,v,bad⟩))))
  rw [z,mul_zero,zero_mul]

theorem Along.top_at_origin (hK : Body K) (div : TransformDivisor K f)
    (an : AnalyticOnNhd ℂ f univ) {m : V} (real : ∃ y, m = axis y)
    {d : ℕ} (e : Along f m d) {v : V} (nz : lineJet f d m v ≠ 0) :
    lineJet f d m 0 ≠ 0 := by
  intro zero
  have sm : (0:ℂ) • v = 0 := by ext1 x; exact zero_mul _
  have one : (1:ℂ) • v = v := by ext1 x; exact one_mul _
  have lim := e.trace_zero hK div an real (u := v) ⟨1,by rwa [one]⟩ 0 (by rwa [sm])
  obtain ⟨y,rfl⟩ := real
  have at0 : ∀ t, tiltTrace K (axis y) v t 0 = 1 := by
    intro t
    rw [tiltTrace,sm,zero_add,axis_scale,real_normalizer]
    exact div_self (Complex.ofReal_ne_zero.mpr (hK.laplace_pos _).ne')
  simp_rw [at0] at lim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds lim)

/-- Recover the normalized leading factor on the whole dual. No input
about the degree, the jets, or the zeros of individual factors is needed. -/
theorem CommonTilts.separate (tilts : CommonTilts K H) (hK : Body K)
    (div : TransformDivisor K f) (an : AnalyticOnNhd ℂ f univ) (ht : FiniteType f)
    (unit : f 0 ≠ 0) (uni : UniformExpansion f H) : SeparatedTop f H := by
  classical
  obtain ⟨L,good⟩ := tilts
  obtain ⟨d,expan,i,hi,v,nz⟩ := effective_degree uni unit ⟨_,L.slope 0⟩
  obtain ⟨D,p⟩ := L.jet_polynomials uni d
  choose P deg ev using p
  have exc : {x | lineJet f d (L.dir x) v = 0}.Countable := by
    by_contra many
    have inf : {x | lineJet f d (L.dir x) v = 0}.Infinite := fun h => many h.countable
    have z : P v = 0 := by
      apply eq_of_infinite_eval_eq _ _ (inf.mono ?_)
      intro x hx
      change (P v).eval x = (0 : ℂ[X]).eval x
      rw [ev,eval_zero]
      exact hx
    apply nz
    have e := L.extend an (k := d) (u := v) (v := v) (c := 0)
      (fun x => by rw [mul_zero,← ev,z,eval_zero]) i hi
    simpa using e
  have slopes (u : V) : ∃ S W : Set ℂ, ¬ S.Countable ∧ W.Countable ∧
      ∀ x ∈ S, lineJet f d (L.dir x) 0 ≠ 0 ∧ (∃ y, L.dir x = axis y) ∧
        ∀ w, Tendsto (fun t => tiltTrace K (L.dir x) u t w) atTop (𝓝 0) → w ∈ W := by
    obtain ⟨S,W,many,c,real⟩ := good u
    refine ⟨{x ∈ S | lineJet f d (L.dir x) v ≠ 0},W,?_,c,?_⟩
    · intro small
      apply many
      exact (small.union exc).mono fun x hx => or_iff_not_imp_right.mpr fun h => ⟨hx,h⟩
    · rintro x ⟨hx,hv⟩
      exact ⟨(expan _ (L.slope x)).top_at_origin hK div an (real x hx).1 hv,real x hx⟩
  have line (u : V) : ∃ c : ℂ, ∀ j ∈ H, lineJet f d j u = lineJet f d j 0 * c := by
    obtain ⟨S,W,many,c,regular⟩ := slopes u
    let Q (x z : ℂ) := lineJet f d (L.dir x) (z • u) / lineJet f d (L.dir x) 0
    have zero : (0:ℂ) • u = 0 := by ext1 y; exact zero_mul _
    have ray (x : ℂ) (hx : x ∈ S) : Ray (Q x) := by
      simpa only [Q,zero_add] using (ht.jet an d (L.dir x)).shifted_ray
        (analytic_lineJet an d _) 0 u (regular x hx).1
    have zeros (x : ℂ) (hx : x ∈ S) (w : ℂ) (hw : Q x w = 0) : w ∈ W := by
      obtain ⟨n0,real,death⟩ := regular x hx
      have z := (div_eq_zero_iff.mp hw).resolve_right n0
      exact death w ((expan _ (L.slope x)).trace_zero hK div an real
        (u := u) ⟨0,by rwa [zero]⟩ w z)
    obtain ⟨F,_,same⟩ := Edge.common_leading many c (fun z : ℂ => P (z • u)) Q D
      (fun z => deg _) (fun x hx => by rw [zero,ev]; exact (regular x hx).1)
      ray zeros (fun x hx z => by
        unfold Q
        rw [ev,zero,ev,mul_div_cancel₀ _ (regular x hx).1])
    refine ⟨F 1,L.extend an (fun x => ?_)⟩
    have eq := congrArg (eval x) (same 1)
    have one : (1:ℂ) • u = u := by ext1 y; exact one_mul _
    rw [one,zero,ev,eval_C_mul,ev,mul_comm (F 1)] at eq
    exact eq
  obtain ⟨S,_,many,_,reg⟩ := slopes 0
  obtain ⟨x,hx⟩ := (show S.Infinite from fun h => many h.countable).nonempty
  have x0 := (reg x hx).1
  let J := lineJet f d (L.dir x)
  let Q := fun u => J u / J 0
  have type : FiniteType Q := by
    obtain ⟨A,R,ha,hr,b⟩ := ht.jet an d (L.dir x)
    refine ⟨A / ‖J 0‖,R,by positivity,hr,fun u => ?_⟩
    rw [show Q u = J u / J 0 from rfl,norm_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (b u) (norm_nonneg _)
  have aq : AnalyticOnNhd ℂ Q univ := fun u _ =>
    ((analytic_lineJet an d (L.dir x)) u (mem_univ _)).div analyticAt_const x0
  have sep (j : V) (hj : j ∈ H) (u : V) : lineJet f d j u = lineJet f d j 0 * Q u := by
    obtain ⟨c,h⟩ := line u
    have e : Q u = c := by
      unfold Q J
      rw [h (L.dir x) (L.slope x),mul_div_cancel_left₀ _ x0]
    rw [e,h _ hj]
  refine ⟨d,Q,type,aq,div_self x0,⟨_,L.slope x,x0⟩,?_,fun j hj => ⟨expan j hj,sep j hj⟩⟩
  have inv (y : ℂ) (hy : y ∈ S) (v : V) (t : ℂ) : Q (v + t • L.dir y) = Q v := by
    apply mul_left_cancel₀ (reg y hy).1
    rw [← sep (L.dir y) (L.slope y),← sep (L.dir y) (L.slope y)]
    exact (expan _ (L.slope y)).invariant v t
  obtain ⟨y,hy,ne⟩ : ∃ y ∈ S, y ≠ x := by
    by_contra! h
    exact many ((countable_singleton x).mono fun y hy => h y hy)
  intro j hj w
  obtain ⟨a,b,rfl⟩ := L.span j hj
  let t := (b - a*x)/(y-x)
  have e : (a-t)*x + t*y = b := by
    have e := div_mul_cancel₀ (b-a*x) (sub_ne_zero.mpr ne)
    unfold t
    linear_combination e
  have split : a • L.a + b • L.b = (a-t) • L.dir x + t • L.dir y := by
    ext1 u
    change a * L.a u + b * L.b u =
      (a-t)*(L.a u + x * L.b u) + t*(L.a u + y * L.b u)
    linear_combination -(L.b u) * e
  rw [split,← add_assoc,inv y hy,inv x hx]

end Matheron.Liu
