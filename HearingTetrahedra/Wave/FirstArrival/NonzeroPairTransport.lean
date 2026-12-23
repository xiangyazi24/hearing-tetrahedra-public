import HearingTetrahedra.Rigidity.Statements
import HearingTetrahedra.FirstActive.NonzeroPair
import HearingTetrahedra.FirstActive.Scale
import Mathlib.Tactic

/-! # Normalized partition charts and transport of first contacts -/

noncomputable section

open HearingTetrahedra.FourFacePaths HearingTetrahedra.TetraGram
open scoped Pointwise RealInnerProductSpace

namespace HearingTetrahedra.FirstActive

/-- Positive dilation carries the common foot to the common foot. -/
theorem markedFoot_smul (v : Face → Point) (hv : AffineIndependent ℝ v)
    {s : ℝ} (hs : 0 < s) (a b c d : Face) :
    markedFoot (s • v) a b c d = s • markedFoot v a b c d := by
  have hp : 0 < s⁻¹ := inv_pos.mpr hs
  have hratio (u w : Point) :
      ⟪s⁻¹ • w, s⁻¹ • u + s⁻¹ • w⟫ / ‖s⁻¹ • u + s⁻¹ • w‖ ^ 2 =
        ⟪w, u+w⟫ / ‖u+w‖ ^ 2 := by
    rw [← smul_add, real_inner_smul_left, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hp, mul_pow]
    rw [show s⁻¹ * (s⁻¹ * ⟪w, u + w⟫) = (s⁻¹)^2 * ⟪w, u + w⟫ by ring]
    exact mul_div_mul_left _ _ (pow_ne_zero _ hp.ne')
  simp only [markedFoot, grad_smul v hv hs, hratio, Pi.smul_apply,
    smul_add, smul_sub, smul_smul]
  rw [mul_comm s]

/-- Signed mark coordinates are unchanged if the point and tetrahedron are both scaled. -/
theorem marked_bary_smul (v : Face → Point) (hv : AffineIndependent ℝ v)
    {s : ℝ} (hs : 0 < s) (i : Face) (p : Point) :
    bary (s • v) i (s • p) = bary v i p := by
  rw [bary_smul v hv hs, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

/-- First-active time scales and is independent of the face index convention. -/
theorem firstActive_relabel_smul (v : Face → Point) (hv : AffineIndependent ℝ v)
    {s : ℝ} (hs : 0 < s) (σ : Equiv.Perm Face)
    (hne : {t | FeasibleTriangle v t}.Nonempty) :
    firstActive ((s • v) ∘ σ) = (s : WithTop ℝ) * firstActive v := by
  rw [firstActive_permute _ (affineIndependent_smul v hv hs) σ, firstActive_smul v hv hs hne]

/-- The four normalized face normals of a saturated partition determine the chart.
The scalar comparison is stated after normalization; the physical radius and
determinant calculation supplying it is independent of the dot-product algebra. -/
def NonzeroPairChart.ofNormalizedPair {v : Face → Point}
    (hv : AffineIndependent ℝ v) (σ : Equiv.Perm Face)
    (hab : ⟪grad v (σ 0), grad v (σ 1)⟫ = 0)
    (hcd : ⟪grad v (σ 2), grad v (σ 3)⟫ = 0)
    (hu : ‖grad v (σ 0) + grad v (σ 1)‖ ^ 2 = 1)
    (hx : 0 < ‖grad v (σ 0)‖ ^ 2) (hx' : 0 < ‖grad v (σ 1)‖ ^ 2)
    (hy : 0 < ‖grad v (σ 2)‖ ^ 2) (hy' : 0 < ‖grad v (σ 3)‖ ^ 2)
    (horient : 1 ≤ ‖grad v (σ 0)‖ ^ 2 + ‖grad v (σ 2)‖ ^ 2)
    (hH : 0 < ⟪grad v (σ 0), grad v (σ 2)⟫ +
      ‖grad v (σ 0)‖ ^ 2 * ‖grad v (σ 2)‖ ^ 2)
    (hD : (⟪grad v (σ 0), grad v (σ 2)⟫ +
      ‖grad v (σ 0)‖ ^ 2 * ‖grad v (σ 2)‖ ^ 2)^2 <
      ‖grad v (σ 0)‖ ^ 2 * ‖grad v (σ 2)‖ ^ 2 *
      ‖grad v (σ 1)‖ ^ 2 * ‖grad v (σ 3)‖ ^ 2)
    (hcomp : (1/2 : ℝ) * ‖grad v (σ 0)‖ ^ 2 * ‖grad v (σ 2)‖ ^ 2 *
      ‖grad v (σ 1)‖ ^ 2 * ‖grad v (σ 3)‖ ^ 2 ≤
      (⟪grad v (σ 0), grad v (σ 2)⟫ +
        ‖grad v (σ 0)‖ ^ 2 * ‖grad v (σ 2)‖ ^ 2)^2) : NonzeroPairChart v := by
  let a := grad v (σ 0)
  let b := grad v (σ 1)
  let c := grad v (σ 2)
  let d := grad v (σ 3)
  let x : ℝ := ‖a‖ ^ 2
  let y : ℝ := ‖c‖ ^ 2
  let H : ℝ := ⟪a,c⟫ + x*y
  have hsum : a+b+c+d=0 := by
    have he : ∑ i, grad v (σ i) = ∑ i, grad v i := Equiv.sum_comp σ (grad v)
    rw [grad_sum] at he
    simpa only [Fin.sum_univ_four, a, b, c, d] using he
  change ⟪a,b⟫ = 0 at hab
  change ⟪c,d⟫ = 0 at hcd
  change ‖a+b‖^2 = 1 at hu
  have hcda : c+d = -(a+b) := by
    apply eq_neg_of_add_eq_zero_left
    rwa [show (c+d)+(a+b)=a+b+c+d by abel]
  have hn₁ : ‖b‖^2 = 1-x := by
    rw [norm_add_sq_real, hab] at hu
    dsimp [x]
    linarith
  have hn₂ : ‖d‖^2 = 1-y := by
    have he : ‖c+d‖^2 = (1 : ℝ) := by rw [hcda, norm_neg, hu]
    rw [norm_add_sq_real, hcd] at he
    dsimp [y]
    linarith
  change 0 < x at hx
  change 0 < y at hy
  change 0 < ‖b‖^2 at hx'
  change 0 < ‖d‖^2 at hy'
  rw [hn₁] at hx'
  rw [hn₂] at hy'
  have hac : ⟪a,c⟫ = H-x*y := by unfold H; ring
  have had : ⟪a,d⟫ = -x*(1-y)-H := by
    have he := congrArg (fun p : Point => ⟪a,p⟫) hcda
    simp only [inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq, hab, hac] at he
    change H - x*y + ⟪a,d⟫ = -(x+0) at he
    linear_combination he
  have hbc : ⟪b,c⟫ = -(1-x)*y-H := by
    have he := congrArg (fun p : Point => ⟪p,c⟫) (congrArg Neg.neg hcda)
    simp only [inner_neg_left, neg_neg, inner_add_left, real_inner_self_eq_norm_sq,
      real_inner_comm c d, hcd, hac] at he
    change -(y+0) = H-x*y+⟪b,c⟫ at he
    linear_combination -he
  have hbd : ⟪b,d⟫ = H-(1-x)*(1-y) := by
    have he := congrArg (fun p : Point => ⟪b,p⟫) hcda
    simp only [inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq,
      real_inner_comm a b, hab, hn₁, hbc] at he
    linear_combination he
  have hres₁ : ‖a+c‖^2 = x+y-2*x*y+2*H := by
    rw [norm_add_sq_real, hac]
    change x + _ + y = _
    ring
  have hres₂ : ‖a+d‖^2 = 1-(x+y-2*x*y+2*H) := by
    rw [norm_add_sq_real, had, hn₂]
    change x + _ + (1-y) = _
    ring
  change H^2 < x*y*‖b‖^2*‖d‖^2 at hD
  change (1/2 : ℝ)*x*y*‖b‖^2*‖d‖^2 ≤ H^2 at hcomp
  rw [hn₁, hn₂] at hD hcomp
  exact ⟨hv, σ, x, y, H, hx, by linarith, hy, by linarith, horient, hH, hcomp,
    sub_pos.mpr hD, rfl, hn₁, rfl, hn₂, hac, had, hbc, hbd, hab, hcd, hres₁, hres₂⟩

end HearingTetrahedra.FirstActive

namespace HearingTetrahedra.Rigidity

open FirstActive

/-- The convex hull of the three contact points scales, even if some coincide. -/
theorem contactSet_smul (s : ℝ) (q : Triple) :
    contactSet (s • q) = (fun x : Point => s • x) '' contactSet q := by
  rcases q with ⟨X,Y,Z⟩
  simp only [contactSet, Prod.smul_fst, Prod.smul_snd]
  have h := (LinearMap.lsmul ℝ Point s).image_convexHull {X, Y, Z}
  simp only [Set.image_insert_eq, Set.image_singleton, LinearMap.lsmul_apply] at h
  exact h.symm

/-- Relabeling leaves minimizing hulls and their physical lengths unchanged. -/
theorem minimizingContactSet_permute {v : Face → Point} (hv : AffineIndependent ℝ v)
    (σ : Equiv.Perm Face) (L : ℝ) (S : Set Point) :
    MinimizingContactSet (v ∘ σ) L S ↔ MinimizingContactSet v L S := by
  constructor
  · rintro ⟨q, hS, hq, hL, hm⟩
    exact ⟨q, hS, (feasibleTriangle_permute v hv σ q).mp hq, hL,
      fun u hu => hm u ((feasibleTriangle_permute v hv σ u).mpr hu)⟩
  · rintro ⟨q, hS, hq, hL, hm⟩
    exact ⟨q, hS, (feasibleTriangle_permute v hv σ q).mpr hq, hL,
      fun u hu => hm u ((feasibleTriangle_permute v hv σ u).mp hu)⟩

/-- Dilation maps a minimizing contact hull to a minimizing contact hull without a nondegeneracy
hypothesis on the three contact points. -/
theorem minimizingContactSet_smul {v : Face → Point} (hv : AffineIndependent ℝ v)
    {s : ℝ} (hs : 0 < s) {L : ℝ} {S : Set Point} (h : MinimizingContactSet v L S) :
    MinimizingContactSet (s • v) (s*L) ((fun x : Point => s • x) '' S) := by
  obtain ⟨q, hS, hq, hL, hm⟩ := h
  refine ⟨s • q, (contactSet_smul s q).trans (congrArg _ hS),
    (feasibleTriangle_smul v hv hs q).mpr hq, ?_, ?_⟩
  · rw [trianglePerimeter_smul q hs, hL]
  · intro u hu
    let u₀ : Triple := s⁻¹ • u
    have he : s • u₀ = u := by simp [u₀, smul_smul, mul_inv_cancel₀ hs.ne']
    have hv₀ : FeasibleTriangle v u₀ :=
      (feasibleTriangle_smul v hv hs u₀).mp (he.symm ▸ hu)
    rw [← he, trianglePerimeter_smul q hs, trianglePerimeter_smul u₀ hs]
    exact mul_le_mul_of_nonneg_left (hm u₀ hv₀) hs.le

/-- A scaled minimizing hull recovers the original minimizing hull. -/
theorem minimizingContactSet_smul_iff {v : Face → Point} (hv : AffineIndependent ℝ v)
    {s : ℝ} (hs : 0 < s) {L : ℝ} {S : Set Point} :
    MinimizingContactSet (s • v) (s*L) ((fun x : Point => s • x) '' S) ↔
      MinimizingContactSet v L S := by
  refine ⟨fun h => ?_, minimizingContactSet_smul hv hs⟩
  have hh := minimizingContactSet_smul (affineIndependent_smul v hv hs) (inv_pos.mpr hs) h
  rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul, ← mul_assoc,
    inv_mul_cancel₀ hs.ne', one_mul, Set.image_image] at hh
  simpa [Function.comp_def, smul_smul, hs.ne'] using hh

end HearingTetrahedra.Rigidity
