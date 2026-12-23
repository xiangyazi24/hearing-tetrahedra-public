import HearingTetrahedra.CumulativeOrders.BallsArea
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Support data for the cumulative area-normal orders

The geometric comparisons are in the other modules of this directory.
-/

noncomputable section
namespace HearingTetrahedra.ContactTypes

open TetraGram FourFacePaths WithLp
open scoped BigOperators RealInnerProductSpace

/-- The affine mean of the four physical cumulative points in a row. -/
def mean (p : Fin 4 → Point) (w : Fin 4 → ℝ) : Point := ∑ i, w i • p i

/-- Variance as a function on the standard simplex of four weights. -/
def variance (p : Fin 4 → Point) (w : Fin 4 → ℝ) : ℝ :=
  (∑ i, w i * ‖p i‖ ^ 2) - ‖mean p w‖ ^ 2

/-- The parallel-axis identity, with arbitrary fixed anchor. -/
private theorem shifted (p : Fin 4 → Point) (w : Fin 4 → ℝ)
    (hs : ∑ i, w i = 1) (a : Point) :
    variance p w = (∑ i, w i * ‖p i - a‖ ^ 2) - ‖mean p w - a‖ ^ 2 := by
  have ht (i : Fin 4) : w i * ‖p i - a‖ ^ 2 =
      w i * ‖p i‖ ^ 2 + w i * ‖a‖ ^ 2 - 2 * ⟪w i • p i, a⟫ := by
    rw [norm_sub_sq_real, real_inner_smul_left]
    ring
  have hsum : (∑ i, w i * ‖p i - a‖ ^ 2) =
      (∑ i, w i * ‖p i‖ ^ 2) + ‖a‖ ^ 2 - 2 * ⟪mean p w, a⟫ := by
    simp only [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hs, one_mul, ← sum_inner, mean]
  rw [hsum, norm_sub_sq_real]
  unfold variance mean
  ring

/-- A perturbation of a simplex point towards its i-th vertex. -/
private def move (w : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) (j : Fin 4) : ℝ :=
  (1 - t) * w j + if j = i then t else 0

/-- The perturbation acts affinely on every scalar average. -/
private theorem move_sum (w v : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) :
    (∑ j, move w i t j * v j) = (1-t) * (∑ j, w j * v j) + t * v i := by
  classical
  have h (j : Fin 4) : move w i t j * v j =
      (1-t) * (w j * v j) + if j = i then t * v i else 0 := by
    by_cases hj : j = i <;> simp [move, hj, add_mul, mul_assoc]
  simp [h, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Unit mass and nonnegativity are preserved for 0 ≤ t ≤ 1. -/
private theorem move_mem {w : Fin 4 → ℝ} (hw : w ∈ stdSimplex ℝ (Fin 4))
    (i : Fin 4) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    move w i t ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨fun j => add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hw.1 j)) ?_, ?_⟩
  · split_ifs <;> positivity
  · have h := move_sum w (fun _ => 1) i t
    simp only [mul_one, hw.2] at h
    linarith

/-- The affine mean after the vertex perturbation. -/
private theorem move_mean (p : Fin 4 → Point) (w : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) :
    mean p (move w i t) = (1-t) • mean p w + t • p i := by
  have h (j : Fin 4) : move w i t j • p j =
      (1-t) • (w j • p j) + if j = i then t • p i else 0 := by
    by_cases hj : j = i <;> simp [move, hj, add_smul, mul_smul]
  simp [mean, h, Finset.sum_add_distrib, ← Finset.smul_sum]

/-- Optimal simplex weights give an upper bound on each squared vertex distance. -/
private theorem at_max {p : Fin 4 → Point} {w : Fin 4 → ℝ}
    (hw : w ∈ stdSimplex ℝ (Fin 4))
    (hm : ∀ u ∈ stdSimplex ℝ (Fin 4), variance p u ≤ variance p w) (i : Fin 4) :
    ‖p i - mean p w‖ ^ 2 ≤ variance p w := by
  by_contra! hi
  let d := ‖p i - mean p w‖ ^ 2
  let g := d - variance p w
  have hd : 0 ≤ d := sq_nonneg _
  have hg : 0 < g := sub_pos.mpr hi
  let t := g / (g + d + 1)
  have hden : 0 < g + d + 1 := by linarith
  have ht : 0 < t := div_pos hg hden
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hdt : d * t < g := by
    dsimp only [t]
    rw [← mul_div_assoc, div_lt_iff₀ hden]
    nlinarith [sq_nonneg g]
  have htmem := move_mem hw i ht.le ht1
  have hbad := hm (move w i t) htmem
  have hbase : (∑ j, w j * ‖p j - mean p w‖ ^ 2) = variance p w := by
    simpa using (shifted p w hw.2 (mean p w)).symm
  have hmean : mean p (move w i t) - mean p w = t • (p i - mean p w) := by
    rw [move_mean]
    module
  rw [shifted p (move w i t) htmem.2 (mean p w), move_sum, hbase, hmean,
    norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow] at hbad
  change (1-t) * variance p w + t * d - t ^ 2 * d ≤ variance p w at hbad
  have hgain := mul_pos ht (sub_pos.mpr hdt)
  dsimp only [g] at hgain
  nlinarith

/-- Boundary weights, allowing zeros, at a finite row's minimum ball. -/
structure Row (p : Fin 4 → Point) where
  /-- Nonnegative unit-mass barycentric weights. -/
  weight : Fin 4 → ℝ
  /-- Weight vector lies in the standard simplex. -/
  simplex : weight ∈ stdSimplex ℝ (Fin 4)
  /-- Nonnegative radius in physical coordinates. -/
  radius : ℝ
  /-- All four physical vertices lie in this ball. -/
  encloses : CumulativeOrders.Encloses p (mean p weight) radius
  /-- Positively weighted vertices lie on the sphere. -/
  touches : ∀ i, 0 < weight i → ‖p i - mean p weight‖ = radius

/-- Every quadruple of points has a least enclosing ball with such weights. -/
theorem row_exists (p : Fin 4 → Point) : Nonempty (Row p) := by
  classical
  have hn : (stdSimplex ℝ (Fin 4)).Nonempty :=
    ⟨_, single_mem_stdSimplex ℝ (0 : Fin 4)⟩
  have hc : Continuous (variance p) := by
    unfold variance mean
    fun_prop
  obtain ⟨w, hw, hm⟩ := (isCompact_stdSimplex ℝ (Fin 4)).exists_isMaxOn hn hc.continuousOn
  have hb := at_max (p := p) hw (fun u hu => hm hu)
  have hv : 0 ≤ variance p w := (sq_nonneg _).trans (hb 0)
  have hsq := Real.sq_sqrt hv
  have hroot := Real.sqrt_nonneg (variance p w)
  refine ⟨⟨w, hw, Real.sqrt (variance p w), fun i => ?_, fun i hi => ?_⟩⟩
  · have := hb i
    nlinarith [norm_nonneg (p i - mean p w)]
  · let e : Fin 4 → ℝ := fun j => w j * (variance p w - ‖p j - mean p w‖ ^ 2)
    have he (j : Fin 4) : 0 ≤ e j := mul_nonneg (hw.1 j) (sub_nonneg.mpr (hb j))
    have hbase : (∑ j, w j * ‖p j - mean p w‖ ^ 2) = variance p w := by
      simpa using (shifted p w hw.2 (mean p w)).symm
    have hez : ∑ j, e j = 0 := by
      simp only [e, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2, one_mul,
        hbase, sub_self]
    have hsingle := Finset.single_le_sum (s := Finset.univ) (f := e) (fun j _ => he j)
      (Finset.mem_univ i)
    rw [hez] at hsingle
    have hi0 := (mul_eq_zero.mp (le_antisymm hsingle (he i))).resolve_left hi.ne'
    nlinarith [norm_nonneg (p i - mean p w)]

/-- The ball of the weights has the least radius among all balls that contain the four points. -/
theorem Row.minimum {p : Fin 4 → Point} (h : Row p) : CumulativeOrders.MinimumRadius p h.radius := by
  classical
  have hex : ∃ j, 0 < h.weight j := by
    by_contra! hn
    have hz (j : Fin 4) := le_antisymm (hn j) (h.simplex.1 j)
    have hh := h.simplex.2
    simp [hz] at hh
  obtain ⟨j, hj⟩ := hex
  let f : Fin 4 → Fin 4 := fun i => if 0 < h.weight i then i else j
  refine CumulativeOrders.minimumRadius_of_sphere_weights p (mean p h.weight) h.encloses f h.weight
    h.simplex.1 h.simplex.2 ?_ ?_ (by decide)
  · unfold mean
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < h.weight i
    · simp [f, hi]
    · have hz := le_antisymm (le_of_not_gt hi) (h.simplex.1 i)
      simp [f, hz]
  · intro i
    by_cases hi : 0 < h.weight i
    · simpa [f, hi] using h.touches i hi
    · simpa [f, hi] using h.touches j hj

/-- The outward area vectors. -/
def steps (v : Face → Point) (i : Face) : Point := toLp 2 (AreaNormals.outwardAreaVector v i)

/-- The array of the three unoriented physical cumulative rows. -/
def points (v : Face → Point) : Fin 3 → Fin 4 → Point := CumulativeOrders.cumulativeOrdersOfSteps (steps v)

/-- The weights and the radius of the least ball that contains the partial sums of the order `k`,
chosen by the axiom of choice. For a nondegenerate tetrahedron they are unique. -/
def certificate (v : Face → Point) (k : Fin 3) : Row (points v k) :=
  Classical.choice (row_exists _)

/-- The orders with the greatest radius. -/
def winners (v : Face → Point) : Finset (Fin 3) := by
  classical
  exact Finset.univ.filter (fun k => ∀ j, (certificate v j).radius ≤ (certificate v k).radius)

/-- The tetrahedron has four contacts: some order with the greatest radius has all four partial sums
on its least enclosing sphere. -/
def FourOn (v : Face → Point) : Prop := ∃ k ∈ winners v, ∀ i,
  ‖points v k i - mean (points v k) (certificate v k).weight‖ = (certificate v k).radius

/-- Exactly `m` maximizing orders have four positive weights, and every maximizing order has this
property. -/
def Interior (v : Face → Point) (m : ℕ) : Prop :=
  (winners v).card = m ∧ ∀ k ∈ winners v, ∀ i, 0 < (certificate v k).weight i

/-- Strict positivity in a row gives the library PositiveBall. -/
theorem Row.positive {p : Fin 4 → Point} (h : Row p) (hp : ∀ i, 0 < h.weight i) :
    CumulativeOrders.PositiveBall p (mean p h.weight) h.radius :=
  ⟨fun i => h.touches i (hp i), h.weight, hp, h.simplex.2, rfl⟩

/-- After a permutation of the faces, the least enclosing sphere of a maximizing order is supported
by an acute triangle with vertices `0`, `X` and `Z`. The two orders with this triangle differ in the
fourth point, `Y` or `Z - Y`. For `both = true` both of these points lie on the sphere, and for
`both = false` exactly one. -/
def Triangle (v : Face → Point) (both : Bool) : Prop :=
  ∃ (σ : Equiv.Perm Face) (O : Point) (r : ℝ),
    let a := steps v (σ 0)
    let Z := a + steps v (σ 1)
    let Y := -steps v (σ 2)
    CumulativeOrders.PositiveBall (![0,a,Z] : Fin 3 → Point) O r ∧ ‖Y-O‖ ≤ r ∧ ‖(Z-Y)-O‖ ≤ r ∧
      (‖Y-O‖ = r ∨ ‖(Z-Y)-O‖ = r) ∧ ((‖Y-O‖ = r ∧ ‖(Z-Y)-O‖ = r) ↔ both = true)

/-- The Crelle numerator of an order: the product of the squares of the two diagonals minus the
products of the squares of the two pairs of opposite sides. -/
def numerator (p : Fin 4 → Point) : ℝ :=
  ‖p 0-p 2‖^2 * ‖p 1-p 3‖^2 - ‖p 0-p 1‖^2 * ‖p 2-p 3‖^2 -
    ‖p 0-p 3‖^2 * ‖p 1-p 2‖^2

/-- After a permutation of the faces, the sum of two area vectors is a diameter of the least
enclosing sphere, and the other two partial sums lie on the sphere. The Crelle numerator is zero for
`zero = true` and nonzero for `zero = false`. -/
def Pair (v : Face → Point) (zero : Bool) : Prop :=
  ∃ σ : Equiv.Perm Face,
    let X := steps v (σ 0)
    let Z := X + steps v (σ 1)
    let Y := -steps v (σ 2)
    let M := (1/2 : ℝ) • Z
    ‖X-M‖ = ‖Z‖/2 ∧ ‖Y-M‖ = ‖Z‖/2 ∧
      (numerator (![0,X,Z,Y] : Fin 4 → Point) = 0 ↔ zero = true)

/-- After a permutation of the faces, one area vector is a diameter of the least enclosing sphere.
For `all = true` all three neighbours lie on the sphere, and for `all = false` exactly two. -/
def Single (v : Face → Point) (all : Bool) : Prop :=
  ∃ σ : Equiv.Perm Face,
    let a := steps v (σ 0)
    let s := fun i : Fin 3 => ‖steps v (σ i.succ)‖^2 + ⟪a, steps v (σ i.succ)⟫
    (∀ i, s i ≤ 0) ∧ s 0 = 0 ∧ s 1 = 0 ∧ ((s 2 = 0) ↔ all = true)

/-- Gram-coordinate calculation for two touched insertions. Here x,z,y are the
squared norms of X,Z,Y; u,v,w are X·Z,X·Y,Z·Y. The three diagonal equations
and the Y,Z-Y touch equations are exactly the equal-sphere equations for
O = a X + b Z. The output gives the one zero dot and all five strict signs
of the four balanced steps, without assuming any dihedral sign. -/
theorem triangle_two_touch_dots (x z y u v w a b : ℝ)
    (hx : 0 < x) (hz : 0 < z) (hy : 0 < y) (hzmy : 0 < z + y - 2*w)
    (hzmx : 0 < x+z-2*u) (hdet : 0 < x*z-u^2)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < 1-a-b)
    (hX : 2*(a*x+b*u)=x) (hZ : 2*(a*u+b*z)=z)
    (hY : 2*(a*v+b*w)=y) (hZY : 2*(a*(u-v)+b*(z-w))=z+y-2*w) :
    y = w ∧ 0 < x-u ∧ 0 < v ∧ 0 < u-v ∧ 0 < w-v ∧ 0 < z-u-w+v := by
  have ax : 2*a*(x*z-u^2) = z*(x-u) := by
    linear_combination z*hX-u*hZ
  have bz : 2*b*(x*z-u^2) = x*(z-u) := by
    linear_combination x*hZ-u*hX
  have cu : 2*(1-a-b)*(x*z-u^2) = u*(x+z-2*u) := by
    linear_combination -ax-bz
  have hx' : 0 < x-u := by
    by_contra! h
    linarith [mul_pos (mul_pos (by norm_num : (0:ℝ)<2) ha) hdet,
      mul_nonpos_of_nonneg_of_nonpos hz.le h]
  have hz' : 0 < z-u := by
    by_contra! h
    linarith [mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hb) hdet,
      mul_nonpos_of_nonneg_of_nonpos hx.le h]
  have hu : 0 < u := by
    by_contra! h
    linarith [mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hc) hdet,
      mul_nonpos_of_nonpos_of_nonneg h hzmx.le]
  have hyw : y = w := by nlinarith only [hZ,hY,hZY]
  rw [hyw] at hy hzmy hY
  have hzw : 0 < z-w := by linarith
  have hh : (2*a)*(z*v-u*w)=0 := by linear_combination z*hY-w*hZ
  have hh' := (mul_eq_zero.mp hh).resolve_left (mul_pos (by norm_num : (0:ℝ)<2) ha).ne'
  have he : z*v=u*w := sub_eq_zero.mp hh'
  have test (s d : ℝ) (hs : z*s=d) (hd : 0 < d) : 0 < s := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hz.le h]
  refine ⟨hyw, hx', test _ _ he (mul_pos hu hy), ?_, ?_, ?_⟩
  · apply test _ (u*(z-w)) _ (mul_pos hu hzw)
    linear_combination -he
  · apply test _ ((z-u)*w) _ (mul_pos hz' hy)
    linear_combination -he
  · apply test _ ((z-u)*(z-w)) _ (mul_pos hz' hzw)
    linear_combination he

end HearingTetrahedra.ContactTypes
