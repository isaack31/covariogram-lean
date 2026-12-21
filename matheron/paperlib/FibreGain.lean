import SingleContact

/-! Inside a fixed fibre, a small copy of A controls the mean excess
from above. A large copy gives a lower bound relative to the area of A.
Both estimates hold in either direction of the tilt. -/
open Set MeasureTheory Filter
open scoped RealInnerProductSpace Pointwise Topology
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {J : Set (X × Y)} {A : Set Y} {y : X} {w : Y} {η : ℝ}

def fibreGain (J : Set (X × Y)) (A : Set Y) (x : X) :=
  volume.real (sliceAt J x + A) - volume.real A

theorem gain_int (k : IsCompact J) (ka : IsCompact A) (na : A.Nonempty) :
    IntegrableOn (fibreGain J A) (Prod.fst '' J) := by
  let G := J + ({0} : Set X) ×ˢ A
  have K : IsCompact G := k.add (isCompact_singleton.prod ka)
  have incl : Prod.fst '' J ⊆ Prod.fst '' G := by
    rintro _ ⟨⟨x,z⟩,h,rfl⟩
    obtain ⟨b,hb⟩ := na
    exact ⟨_,⟨_,h,(0,b),⟨rfl,hb⟩,rfl⟩,add_zero x⟩
  have eq : fibreGain J A = excessMass G A := by
    funext x
    have e : sliceAt G x = sliceAt J x + A := by
      ext z
      constructor
      · rintro ⟨⟨u,b⟩,hb,⟨s,a⟩,⟨hs,ha⟩,e⟩
        have hx := congrArg Prod.fst e
        have hz := congrArg Prod.snd e
        change u+s = x at hx
        rw [show s = 0 from hs,add_zero] at hx
        subst u
        exact ⟨b,hb,a,ha,hz⟩
      rintro ⟨b,hb,a,ha,rfl⟩
      exact ⟨(x,b),hb,(0,a),⟨rfl,ha⟩,Prod.ext (add_zero _) rfl⟩
    rw [fibreGain,excessMass,e]
  rw [eq]
  exact (excessMass_integrable K A).mono_set incl

theorem gain_nonneg (k : IsCompact J) (ka : IsCompact A)
    (x : X) (hx : x ∈ Prod.fst '' J) : 0 ≤ fibreGain J A x := by
  obtain ⟨⟨x,z⟩,hz,rfl⟩ := hx
  have inc : shifted A (-z) ⊆ sliceAt J x + A := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨z,hz,a,ha,by change z + a = a - -z; rw [sub_neg_eq_add,add_comm]⟩
  have le := measureReal_mono (μ := volume) inc ((sliceAt_compact k x).add ka).measure_lt_top.ne
  rw [shifted_volume] at le
  exact sub_nonneg.mpr le

private theorem scale_vol (dim : Module.finrank ℝ Y = 2) (T : Set Y) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (s • T) = s^2 * volume.real T := by
  rw [measureReal_def,Measure.addHaar_smul_of_nonneg volume hs,dim,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hs _)]
  rfl

private theorem upper_step (k : IsCompact J) (v : Convex ℝ J) (dim : Module.finrank ℝ Y = 2)
    (ka : IsCompact A) (va : Convex ℝ A) (na : A.Nonempty)
    (p : 0 < η) (e : η ≤ 1) (inc : {w} + η • A ⊆ sliceAt J y)
    (x : X) (hx : x ∈ Prod.fst '' J) {r : ℝ} (pr : 0 < r) (hr : r ≤ 1/2) :
    η/2 * fibreGain J A x * r ≤ volume.real (sliceAt J ((1-r) • x+r • y)) := by
  let B := sliceAt J x
  have nb : B.Nonempty := by
    obtain ⟨⟨x,z⟩,hz,rfl⟩ := hx
    exact ⟨z,hz⟩
  let s := 1-r
  have ps : 0 < s := by unfold s; linarith
  let u := r*η/s
  have pu : 0 < u := by unfold u; positivity
  have us : u ≤ 1 := (div_le_one ps).mpr
    ((mul_le_of_le_one_right pr.le e).trans (by unfold s; linarith))
  have sub : shifted (s • (B + u • A)) (-(r • w)) ⊆ sliceAt J ((1-r) • x+r • y) := by
    rintro _ ⟨_,⟨_,⟨z,hz,_,⟨a,ha,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    have hy : (y,w+η • a) ∈ J := inc ⟨w,rfl,_,⟨a,ha,rfl⟩,rfl⟩
    have mem := v (show (x,z) ∈ J from hz) hy ps.le pr.le (sub_add_cancel _ _)
    change ((1-r) • x+r • y,s • (z+u • a) - -(r • w)) ∈ J
    have su : s*u = r*η := mul_div_cancel₀ _ ps.ne'
    rw [sub_neg_eq_add,smul_add,smul_smul,su,← smul_smul r η a,
      add_assoc,add_comm (r • (η • a)),← smul_add]
    exact mem
  have le := measureReal_mono (μ := volume) sub (sliceAt_compact k _).measure_lt_top.ne
  rw [shifted_volume,scale_vol dim _ ps.le,
    Mean.plane_blend_area dim ka va na (sliceAt_compact k x) (slice_convex v x) nb pu.le] at le
  have cut : s^2 * (u * fibreGain J A x) ≤ volume.real (sliceAt J ((1-r) • x+r • y)) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)) le
    exact le_add_of_nonneg_left (add_nonneg
      (mul_nonneg (sub_nonneg.mpr us) measureReal_nonneg)
      (mul_nonneg (sq_nonneg _) measureReal_nonneg))
  refine le_trans ?_ cut
  rw [show s^2 * (u * fibreGain J A x) = s * (η * fibreGain J A x * r) by
    unfold u; field_simp]
  linarith only [mul_le_mul_of_nonneg_right (show 1/2 ≤ s by unfold s; linarith)
    (mul_nonneg (mul_nonneg p.le (gain_nonneg k ka x hx)) pr.le)]

/-- The upper bound compares the averaged excess with the mean area
of the original sections. A copy of η A in the reference fibre suffices. -/
theorem gain_upper (base : Body (Prod.fst '' J)) (k : IsCompact J)
    (v : Convex ℝ J) (dim : Module.finrank ℝ Y = 2)
    (ka : IsCompact A) (va : Convex ℝ A) (na : A.Nonempty)
    (hy : y ∈ Prod.fst '' J) (p : 0 < η) (e : η ≤ 1) (inc : {w} + η • A ⊆ sliceAt J y)
    (u : X) {t : ℝ} (ht : 2 ≤ t) :
    Real.exp (⟪u,y⟫ - base.support 0 u) * (η/2) / 4 *
      tiltedMean (Prod.fst '' J) u (fibreGain J A) t ≤ t * areaMean J u t := by
  have i : IntegrableOn (fun x => volume.real (sliceAt J x)) (Prod.fst '' J) := by
    have i := excessMass_integrable k (∅ : Set Y)
    unfold excessMass at i
    simpa using i
  have pt : 0 < t := by linarith
  have b := tilted_transfer base u i (fun _ _ => measureReal_nonneg)
    hy (half_pos p) zero_lt_one 0 (fun x hx => by simpa using hx)
    (gain_int k ka na) (gain_nonneg k ka) ht (fun x hx => by
      rw [one_smul,add_zero]
      exact upper_step k v dim ka va na p e inc x hx (inv_pos.mpr pt)
        (by simpa only [one_div] using (inv_le_inv₀ pt (by norm_num : (0:ℝ) < 2)).mpr ht))
  simpa only [one_pow,mul_one,areaMean] using b

/-- On a small cap the reference fibre contains a large multiple of A.
The lower bound retains the size of that multiple. -/
theorem gain_lower (base : Body (Prod.fst '' J)) (k : IsCompact J)
    (v : Convex ℝ J) (dim : Module.finrank ℝ Y = 2)
    (ka : IsCompact A) (na : A.Nonempty)
    (hy : y ∈ Prod.fst '' J) (p : 0 < η) (inc : {w} + η • A ⊆ sliceAt J y)
    (u : X) {t : ℝ} (ht : 2 ≤ t) :
    Real.exp (⟪u,y⟫ - base.support 0 u) * (2*η*volume.real A) / 4 ≤
      t * tiltedMean (Prod.fst '' J) u (fibreGain J A) t := by
  have i := gain_int k ka na
  have pos := gain_nonneg k ka
  rcases (show 0 ≤ volume.real A from measureReal_nonneg).eq_or_lt with z | pa
  · rw [← z,mul_zero,mul_zero,zero_div]
    refine mul_nonneg (by linarith) (div_nonneg ?_ (base.laplace_pos _).le)
    exact setIntegral_nonneg base.compact.measurableSet
      (fun x hx => mul_nonneg (Real.exp_pos _).le (pos x hx))
  refine tilted_lower_at base u i pos hy (by positivity : 0 < 2*η*volume.real A) ?_ t ht
  intro x hx r hr le
  obtain ⟨⟨x,z⟩,hz,rfl⟩ := hx
  let m := (1-r) • x+r • y
  let b := (1-r) • z + r • w
  have sub : shifted ((1+r*η) • A) (-b) ⊆ sliceAt J m + A := by
    rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    have mem : (y,w+η • a) ∈ J := inc ⟨w,rfl,_,⟨a,ha,rfl⟩,rfl⟩
    refine ⟨(1-r) • z + r • (w+η • a),v hz mem (sub_nonneg.mpr le) hr
      (sub_add_cancel _ _),a,ha,?_⟩
    change (1-r) • z + r • (w+η • a) + a = (1+r*η) • a - -b
    unfold b
    rw [add_smul,one_smul,sub_neg_eq_add,smul_add,smul_smul]
    abel
  have bd := measureReal_mono (μ := volume) sub ((sliceAt_compact k m).add ka).measure_lt_top.ne
  rw [shifted_volume,scale_vol dim _ (by positivity)] at bd
  change _ ≤ volume.real (sliceAt J m + A) - volume.real A
  linarith only [bd,mul_nonneg (sq_nonneg (r*η)) pa.le]

end Matheron.Boundary
