import ContactHeights
import GridFrontier

/-! A contact grid carrying the physical rows. The very same
coefficients factor the planar transform and have the prescribed
logarithmic means. In particular one cannot assign different
factorizations to the two signs of a single line. -/
open Set Filter Matheron.Boundary Matheron.Liu Matheron.Contact Matheron.Mean
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)
variable {φ : E ≃L[ℝ] Coords} {K L : Set E} {p q : E}
    {f g : V → ℂ} {r s : C(E,ℝ)} {k : ℕ → ℕ}

/-- The slices C and D include their translations. Taking the two
signs cancels those translations in their support functions. -/
def PhysicalRays (K : Set E) (f g : V → ℂ) (p q : E) (k : ℕ → ℕ)
    (φ : E ≃L[ℝ] Coords) (a b : BaseContact K) (C D : Set X) :=
  ∃ d l : ℕ, Along (recentered f p) b.axis d ∧ Along (recentered g q) a.axis l ∧
    ∀ w : X, ∃ P Q : ℂ → Polynomial ℂ,
      TiltRow K f g p q b.axis a.axis d l (axis (vertical φ w)) (fibreRatio K a.frame a.x) P ∧
      TiltRow K g f q p a.axis b.axis l d (axis (vertical φ w)) (fibreRatio K b.frame b.x) Q ∧
      (P 0).coeff d ≠ 0 ∧ (Q 0).coeff l ≠ 0 ∧
      (∀ z : ℂ, (P z).coeff d * (Q z).coeff l / ((P 0).coeff d * (Q 0).coeff l) =
        Liu.ray (C+D) (axis w) z) ∧
      ∀ c : ℝ, Tendsto (rayMean k (fun t => (P (t*c)).coeff d)) atTop
        (𝓝 (supportValue C 0 (c • w))) ∧
        Tendsto (rayMean k (fun t => (Q (t*c)).coeff l)) atTop (𝓝 (supportValue D 0 (c • w)))

def RayGrid {I J : Set (X × X)} (K : Set E) (f g : V → ℂ) (p q : E) (k : ℕ → ℕ)
    (φ : E ≃L[ℝ] Coords) (F : Family I) (G : Family J) :=
  ∃ (a : F.idx → BaseContact K) (b : G.idx → BaseContact K),
    (∀ i, (a i).axis = axis (first φ (normal i))) ∧
    (∀ j, (b j).axis = axis (second φ (normal j))) ∧
    ∀ i j, PhysicalRays K f g p q k φ (a i) (b j)
      (F.sets i + {F.shift i}) (G.sets j + {G.shift j})

theorem ray_grid (hK : Body K) (hL : Body L)
    (split : PlaneOverlap K L (summand r) (summand s))
    (rates : ∀ u, hK.support 0 u = r u + s u) (fac : Factorization K L f g)
    (hk : StrictMono k) (gf : AxisGrowth f k r) (gg : AxisGrowth g k s)
    (uf : UniformExpansion (recentered f p) {i | ∀ z ∈ directions (summand r), i z = 0})
    (ug : UniformExpansion (recentered g q) {i | ∀ z ∈ directions (summand s), i z = 0})
    (ka : LinearMap.ker (rowMap φ) = directions (summand s))
    (kb : LinearMap.ker (colMap φ) = directions (summand r))
    (chart : Chart K (plot (rowMap φ) (fibreMap φ) (summand r) p)
      (plot (colMap φ) (fibreMap φ) (summand s) q) φ (p+q))
    {F : Family (plot (rowMap φ) (fibreMap φ) (summand r) p)}
    {G : Family (plot (colMap φ) (fibreMap φ) (summand s) q)}
    (h : CentredGrid F G)
    (tf : Tracked K (summand r) (summand s) (rowMap φ) (fibreMap φ) p F)
    (tg : Tracked K (summand s) (summand r) (colMap φ) (fibreMap φ) q G) :
    RayGrid K f g p q k φ F G := by
  have spl := split.1
  have dr := split.2.1
  have ds := split.2.2.1
  obtain ⟨ki,ci,di⟩ := plot_facts hK spl.sum spl.left.1 spl.left.2.1 ds ka (fibreMap φ) p
  obtain ⟨kj,cj,dj⟩ := plot_facts hK (spl.sum.trans (add_comm _ _))
    spl.right.1 spl.right.2.1 dr kb (fibreMap φ) q
  choose a x hx ex ma da la using fun i => (tf i).2
  choose b y hy ey mb db lb using fun j => (tg j).2
  have ea (i) : (a i).axis = axis (first φ (normal i)) := by rw [row_axis (ma i),da i]
  have eb (j) : (b j).axis = axis (second φ (normal j)) := by rw [col_axis (mb j),db j]
  refine ⟨a,b,ea,eb,fun i j => ?_⟩
  have pa (z) : ((a i).frame z).1 = 0 ↔ z ∈ directions (summand s) := by
    rw [ma,← ka,LinearMap.mem_ker]
  have pb (z) : ((b j).frame z).1 = 0 ↔ z ∈ directions (summand r) := by
    rw [mb,← kb,LinearMap.mem_ker]
  have loc := la i _ (hy j)
  have loc' := lb j _ (hx i)
  rw [add_comm (y j)] at loc'
  obtain ⟨d,l,af,ag,rows⟩ := contact_rates hK hL split rates fac hk gf gg uf ug (hx i) (hy j)
    pa pb loc loc'
  have tr := (tf i).1
  have ts := (tg j).1
  rw [F.section_eq] at tr
  rw [G.section_eq] at ts
  have full : Body (F.sets i + {F.shift i} + (G.sets j + {G.shift j})) := by
    rw [show F.sets i + {F.shift i} + (G.sets j + {G.shift j}) =
      F.sets i + G.sets j + {F.shift i} + {G.shift j} by ac_rfl]
    exact SignedCaps.shifted (SignedCaps.shifted (h.body i j) _) _
  refine ⟨d,l,af,ag,fun w => ?_⟩
  obtain ⟨P,Q,row,other,np,nq,_⟩ := rows (vertical φ w)
  refine ⟨P,Q,row,other,np,nq,contact_ray hK ki kj ci cj di dj chart tr ts full w
    (ea i) (eb j) row other ag np nq,fun c => ?_⟩
  have means := contact_means hK hL fac spl.sum rates spl.left.1 spl.right.1 hk gf gg
    (hx i) (hy j) pa pb loc loc' af ag (scale_row row c) (scale_row other c)
    (by simpa using np) (by simpa using nq)
  rw [plot_height ka,plot_height kb,ex,ey,F.section_eq,G.section_eq] at means
  simpa only [Complex.ofReal_mul] using! means

end Matheron.DoubleTilt
